import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part218
import Frankl.CertificateFeatureReplay.Part216
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6976_0_0j0 : SpanFeatureComponent (atomOwner ⟨6976,by decide⟩) 131 (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6976_0_0v (by simp) n6976_0_0t0
private theorem n6976_0_0j1 : SpanFeatureComponent (atomOwner ⟨6976,by decide⟩) 131 (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6976_0_0v (by simp) n6976_0_0t1
private theorem n6976_0_0j2 : SpanFeatureComponent (atomOwner ⟨6976,by decide⟩) 131 (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6976_0_0v (by simp) n6976_0_0t2
private theorem n6976_0_0j3 : SpanFeatureComponent (atomOwner ⟨6976,by decide⟩) 131 (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6976_0_0v (by simp) n6976_0_0t3
private theorem n6976_0_0j5 : SpanFeatureComponent (atomOwner ⟨6976,by decide⟩) 131 (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6976_0_0v (by simp) n6976_0_0t5
private theorem n6976_0_0j6 : SpanFeatureComponent (atomOwner ⟨6976,by decide⟩) 131 (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6976_0_0v (fun _ => activeSpan131) n6976_0_0t6
private theorem n6976_0_0j7 : SpanFeatureComponent (atomOwner ⟨6976,by decide⟩) 131 (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6976_0_0v (by simp) n6976_0_0t7
private theorem n6976_0_0j8 : SpanFeatureComponent (atomOwner ⟨6976,by decide⟩) 131 (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6976_0_0v (by simp) n6976_0_0t8
private theorem n6976_0_0j9 : SpanFeatureComponent (atomOwner ⟨6976,by decide⟩) 131 (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6976_0_0v (by simp) n6976_0_0t9
private theorem n6976_0_0j4 : SpanFeatureComponent (atomOwner ⟨6976,by decide⟩) 131 (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6976_valid endpointValue6977_valid endpointPass6976_4
private theorem n6976_0_0j10 : SpanFeatureComponent (atomOwner ⟨6976,by decide⟩) 131 (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6976_valid endpointValue6977_valid endpointPass6976_10
theorem atomReplay6976 : Numerics.SpanFeatureBounds (atomOwner ⟨6976,by decide⟩) (atomSpan ⟨6976,by decide⟩) (atomLeft ⟨6976,by decide⟩) (atomRight ⟨6976,by decide⟩) := by
  have hs : atomSpan ⟨6976,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6976,by decide⟩ = (⟨29737644371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6976,by decide⟩ = (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6976_0_0j0
  · exact n6976_0_0j1
  · exact n6976_0_0j2
  · exact n6976_0_0j3
  · exact n6976_0_0j4
  · exact n6976_0_0j5
  · exact n6976_0_0j6
  · exact n6976_0_0j7
  · exact n6976_0_0j8
  · exact n6976_0_0j9
  · exact n6976_0_0j10
private theorem n6977_0_0j0 : SpanFeatureComponent (atomOwner ⟨6977,by decide⟩) 131 (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6977_0_0v (by simp) n6977_0_0t0
private theorem n6977_0_0j1 : SpanFeatureComponent (atomOwner ⟨6977,by decide⟩) 131 (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6977_0_0v (by simp) n6977_0_0t1
private theorem n6977_0_0j2 : SpanFeatureComponent (atomOwner ⟨6977,by decide⟩) 131 (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6977_0_0v (by simp) n6977_0_0t2
private theorem n6977_0_0j3 : SpanFeatureComponent (atomOwner ⟨6977,by decide⟩) 131 (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6977_0_0v (by simp) n6977_0_0t3
private theorem n6977_0_0j5 : SpanFeatureComponent (atomOwner ⟨6977,by decide⟩) 131 (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6977_0_0v (by simp) n6977_0_0t5
private theorem n6977_0_0j6 : SpanFeatureComponent (atomOwner ⟨6977,by decide⟩) 131 (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6977_0_0v (fun _ => activeSpan131) n6977_0_0t6
private theorem n6977_0_0j7 : SpanFeatureComponent (atomOwner ⟨6977,by decide⟩) 131 (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6977_0_0v (by simp) n6977_0_0t7
private theorem n6977_0_0j8 : SpanFeatureComponent (atomOwner ⟨6977,by decide⟩) 131 (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6977_0_0v (by simp) n6977_0_0t8
private theorem n6977_0_0j9 : SpanFeatureComponent (atomOwner ⟨6977,by decide⟩) 131 (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6977_0_0v (by simp) n6977_0_0t9
private theorem n6977_0_0j4 : SpanFeatureComponent (atomOwner ⟨6977,by decide⟩) 131 (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6977_valid endpointValue6978_valid endpointPass6977_4
private theorem n6977_0_0j10 : SpanFeatureComponent (atomOwner ⟨6977,by decide⟩) 131 (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6977_valid endpointValue6978_valid endpointPass6977_10
theorem atomReplay6977 : Numerics.SpanFeatureBounds (atomOwner ⟨6977,by decide⟩) (atomSpan ⟨6977,by decide⟩) (atomLeft ⟨6977,by decide⟩) (atomRight ⟨6977,by decide⟩) := by
  have hs : atomSpan ⟨6977,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6977,by decide⟩ = (⟨3717256589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6977,by decide⟩ = (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6977_0_0j0
  · exact n6977_0_0j1
  · exact n6977_0_0j2
  · exact n6977_0_0j3
  · exact n6977_0_0j4
  · exact n6977_0_0j5
  · exact n6977_0_0j6
  · exact n6977_0_0j7
  · exact n6977_0_0j8
  · exact n6977_0_0j9
  · exact n6977_0_0j10
private theorem n6978_0_0j0 : SpanFeatureComponent (atomOwner ⟨6978,by decide⟩) 131 (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) (⟨58083733,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6978_0_0v (by simp) n6978_0_0t0
private theorem n6978_0_0j1 : SpanFeatureComponent (atomOwner ⟨6978,by decide⟩) 131 (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) (⟨58083733,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6978_0_0v (by simp) n6978_0_0t1
private theorem n6978_0_0j2 : SpanFeatureComponent (atomOwner ⟨6978,by decide⟩) 131 (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) (⟨58083733,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6978_0_0v (by simp) n6978_0_0t2
private theorem n6978_0_0j3 : SpanFeatureComponent (atomOwner ⟨6978,by decide⟩) 131 (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) (⟨58083733,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6978_0_0v (by simp) n6978_0_0t3
private theorem n6978_0_0j5 : SpanFeatureComponent (atomOwner ⟨6978,by decide⟩) 131 (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) (⟨58083733,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6978_0_0v (by simp) n6978_0_0t5
private theorem n6978_0_0j6 : SpanFeatureComponent (atomOwner ⟨6978,by decide⟩) 131 (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) (⟨58083733,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6978_0_0v (fun _ => activeSpan131) n6978_0_0t6
private theorem n6978_0_0j7 : SpanFeatureComponent (atomOwner ⟨6978,by decide⟩) 131 (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) (⟨58083733,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6978_0_0v (by simp) n6978_0_0t7
private theorem n6978_0_0j8 : SpanFeatureComponent (atomOwner ⟨6978,by decide⟩) 131 (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) (⟨58083733,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6978_0_0v (by simp) n6978_0_0t8
private theorem n6978_0_0j9 : SpanFeatureComponent (atomOwner ⟨6978,by decide⟩) 131 (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) (⟨58083733,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6978_0_0v (by simp) n6978_0_0t9
private theorem n6978_0_0j4 : SpanFeatureComponent (atomOwner ⟨6978,by decide⟩) 131 (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) (⟨58083733,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6978_valid endpointValue6979_valid endpointPass6978_4
private theorem n6978_0_0j10 : SpanFeatureComponent (atomOwner ⟨6978,by decide⟩) 131 (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) (⟨58083733,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6978_valid endpointValue6979_valid endpointPass6978_10
theorem atomReplay6978 : Numerics.SpanFeatureBounds (atomOwner ⟨6978,by decide⟩) (atomSpan ⟨6978,by decide⟩) (atomLeft ⟨6978,by decide⟩) (atomRight ⟨6978,by decide⟩) := by
  have hs : atomSpan ⟨6978,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6978,by decide⟩ = (⟨1101424507,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6978,by decide⟩ = (⟨58083733,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6978_0_0j0
  · exact n6978_0_0j1
  · exact n6978_0_0j2
  · exact n6978_0_0j3
  · exact n6978_0_0j4
  · exact n6978_0_0j5
  · exact n6978_0_0j6
  · exact n6978_0_0j7
  · exact n6978_0_0j8
  · exact n6978_0_0j9
  · exact n6978_0_0j10
private theorem n6979_0_0j0 : SpanFeatureComponent (atomOwner ⟨6979,by decide⟩) 131 (⟨58083733,88473600,by decide,by decide⟩ : ℚ) (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6979_0_0v (by simp) n6979_0_0t0
private theorem n6979_0_0j1 : SpanFeatureComponent (atomOwner ⟨6979,by decide⟩) 131 (⟨58083733,88473600,by decide,by decide⟩ : ℚ) (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6979_0_0v (by simp) n6979_0_0t1
private theorem n6979_0_0j2 : SpanFeatureComponent (atomOwner ⟨6979,by decide⟩) 131 (⟨58083733,88473600,by decide,by decide⟩ : ℚ) (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6979_0_0v (by simp) n6979_0_0t2
private theorem n6979_0_0j3 : SpanFeatureComponent (atomOwner ⟨6979,by decide⟩) 131 (⟨58083733,88473600,by decide,by decide⟩ : ℚ) (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6979_0_0v (by simp) n6979_0_0t3
private theorem n6979_0_0j5 : SpanFeatureComponent (atomOwner ⟨6979,by decide⟩) 131 (⟨58083733,88473600,by decide,by decide⟩ : ℚ) (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6979_0_0v (by simp) n6979_0_0t5
private theorem n6979_0_0j6 : SpanFeatureComponent (atomOwner ⟨6979,by decide⟩) 131 (⟨58083733,88473600,by decide,by decide⟩ : ℚ) (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6979_0_0v (fun _ => activeSpan131) n6979_0_0t6
private theorem n6979_0_0j7 : SpanFeatureComponent (atomOwner ⟨6979,by decide⟩) 131 (⟨58083733,88473600,by decide,by decide⟩ : ℚ) (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6979_0_0v (by simp) n6979_0_0t7
private theorem n6979_0_0j8 : SpanFeatureComponent (atomOwner ⟨6979,by decide⟩) 131 (⟨58083733,88473600,by decide,by decide⟩ : ℚ) (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6979_0_0v (by simp) n6979_0_0t8
private theorem n6979_0_0j9 : SpanFeatureComponent (atomOwner ⟨6979,by decide⟩) 131 (⟨58083733,88473600,by decide,by decide⟩ : ℚ) (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6979_0_0v (by simp) n6979_0_0t9
private theorem n6979_0_0j4 : SpanFeatureComponent (atomOwner ⟨6979,by decide⟩) 131 (⟨58083733,88473600,by decide,by decide⟩ : ℚ) (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6979_valid endpointValue6980_valid endpointPass6979_4
private theorem n6979_0_0j10 : SpanFeatureComponent (atomOwner ⟨6979,by decide⟩) 131 (⟨58083733,88473600,by decide,by decide⟩ : ℚ) (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6979_valid endpointValue6980_valid endpointPass6979_10
theorem atomReplay6979 : Numerics.SpanFeatureBounds (atomOwner ⟨6979,by decide⟩) (atomSpan ⟨6979,by decide⟩) (atomLeft ⟨6979,by decide⟩) (atomRight ⟨6979,by decide⟩) := by
  have hs : atomSpan ⟨6979,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6979,by decide⟩ = (⟨58083733,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6979,by decide⟩ = (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6979_0_0j0
  · exact n6979_0_0j1
  · exact n6979_0_0j2
  · exact n6979_0_0j3
  · exact n6979_0_0j4
  · exact n6979_0_0j5
  · exact n6979_0_0j6
  · exact n6979_0_0j7
  · exact n6979_0_0j8
  · exact n6979_0_0j9
  · exact n6979_0_0j10
private theorem n6980_0_0j0 : SpanFeatureComponent (atomOwner ⟨6980,by decide⟩) 131 (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) (⟨137683761,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6980_0_0v (by simp) n6980_0_0t0
private theorem n6980_0_0j1 : SpanFeatureComponent (atomOwner ⟨6980,by decide⟩) 131 (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) (⟨137683761,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6980_0_0v (by simp) n6980_0_0t1
private theorem n6980_0_0j2 : SpanFeatureComponent (atomOwner ⟨6980,by decide⟩) 131 (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) (⟨137683761,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6980_0_0v (by simp) n6980_0_0t2
private theorem n6980_0_0j3 : SpanFeatureComponent (atomOwner ⟨6980,by decide⟩) 131 (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) (⟨137683761,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6980_0_0v (by simp) n6980_0_0t3
private theorem n6980_0_0j5 : SpanFeatureComponent (atomOwner ⟨6980,by decide⟩) 131 (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) (⟨137683761,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6980_0_0v (by simp) n6980_0_0t5
private theorem n6980_0_0j6 : SpanFeatureComponent (atomOwner ⟨6980,by decide⟩) 131 (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) (⟨137683761,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6980_0_0v (fun _ => activeSpan131) n6980_0_0t6
private theorem n6980_0_0j7 : SpanFeatureComponent (atomOwner ⟨6980,by decide⟩) 131 (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) (⟨137683761,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6980_0_0v (by simp) n6980_0_0t7
private theorem n6980_0_0j8 : SpanFeatureComponent (atomOwner ⟨6980,by decide⟩) 131 (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) (⟨137683761,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6980_0_0v (by simp) n6980_0_0t8
private theorem n6980_0_0j9 : SpanFeatureComponent (atomOwner ⟨6980,by decide⟩) 131 (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) (⟨137683761,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6980_0_0v (by simp) n6980_0_0t9
private theorem n6980_0_0j4 : SpanFeatureComponent (atomOwner ⟨6980,by decide⟩) 131 (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) (⟨137683761,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6980_valid endpointValue6981_valid endpointPass6980_4
private theorem n6980_0_0j10 : SpanFeatureComponent (atomOwner ⟨6980,by decide⟩) 131 (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) (⟨137683761,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6980_valid endpointValue6981_valid endpointPass6980_10
theorem atomReplay6980 : Numerics.SpanFeatureBounds (atomOwner ⟨6980,by decide⟩) (atomSpan ⟨6980,by decide⟩) (atomLeft ⟨6980,by decide⟩) (atomRight ⟨6980,by decide⟩) := by
  have hs : atomSpan ⟨6980,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6980,by decide⟩ = (⟨29739281527,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6980,by decide⟩ = (⟨137683761,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6980_0_0j0
  · exact n6980_0_0j1
  · exact n6980_0_0j2
  · exact n6980_0_0j3
  · exact n6980_0_0j4
  · exact n6980_0_0j5
  · exact n6980_0_0j6
  · exact n6980_0_0j7
  · exact n6980_0_0j8
  · exact n6980_0_0j9
  · exact n6980_0_0j10
private theorem n6981_0_0j0 : SpanFeatureComponent (atomOwner ⟨6981,by decide⟩) 131 (⟨137683761,209715200,by decide,by decide⟩ : ℚ) (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6981_0_0v (by simp) n6981_0_0t0
private theorem n6981_0_0j1 : SpanFeatureComponent (atomOwner ⟨6981,by decide⟩) 131 (⟨137683761,209715200,by decide,by decide⟩ : ℚ) (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6981_0_0v (by simp) n6981_0_0t1
private theorem n6981_0_0j2 : SpanFeatureComponent (atomOwner ⟨6981,by decide⟩) 131 (⟨137683761,209715200,by decide,by decide⟩ : ℚ) (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6981_0_0v (by simp) n6981_0_0t2
private theorem n6981_0_0j3 : SpanFeatureComponent (atomOwner ⟨6981,by decide⟩) 131 (⟨137683761,209715200,by decide,by decide⟩ : ℚ) (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6981_0_0v (by simp) n6981_0_0t3
private theorem n6981_0_0j5 : SpanFeatureComponent (atomOwner ⟨6981,by decide⟩) 131 (⟨137683761,209715200,by decide,by decide⟩ : ℚ) (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6981_0_0v (by simp) n6981_0_0t5
private theorem n6981_0_0j6 : SpanFeatureComponent (atomOwner ⟨6981,by decide⟩) 131 (⟨137683761,209715200,by decide,by decide⟩ : ℚ) (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6981_0_0v (fun _ => activeSpan131) n6981_0_0t6
private theorem n6981_0_0j7 : SpanFeatureComponent (atomOwner ⟨6981,by decide⟩) 131 (⟨137683761,209715200,by decide,by decide⟩ : ℚ) (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6981_0_0v (by simp) n6981_0_0t7
private theorem n6981_0_0j8 : SpanFeatureComponent (atomOwner ⟨6981,by decide⟩) 131 (⟨137683761,209715200,by decide,by decide⟩ : ℚ) (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6981_0_0v (by simp) n6981_0_0t8
private theorem n6981_0_0j9 : SpanFeatureComponent (atomOwner ⟨6981,by decide⟩) 131 (⟨137683761,209715200,by decide,by decide⟩ : ℚ) (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6981_0_0v (by simp) n6981_0_0t9
private theorem n6981_0_0j4 : SpanFeatureComponent (atomOwner ⟨6981,by decide⟩) 131 (⟨137683761,209715200,by decide,by decide⟩ : ℚ) (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6981_valid endpointValue6982_valid endpointPass6981_4
private theorem n6981_0_0j10 : SpanFeatureComponent (atomOwner ⟨6981,by decide⟩) 131 (⟨137683761,209715200,by decide,by decide⟩ : ℚ) (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6981_valid endpointValue6982_valid endpointPass6981_10
theorem atomReplay6981 : Numerics.SpanFeatureBounds (atomOwner ⟨6981,by decide⟩) (atomSpan ⟨6981,by decide⟩) (atomLeft ⟨6981,by decide⟩) (atomRight ⟨6981,by decide⟩) := by
  have hs : atomSpan ⟨6981,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6981,by decide⟩ = (⟨137683761,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6981,by decide⟩ = (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6981_0_0j0
  · exact n6981_0_0j1
  · exact n6981_0_0j2
  · exact n6981_0_0j3
  · exact n6981_0_0j4
  · exact n6981_0_0j5
  · exact n6981_0_0j6
  · exact n6981_0_0j7
  · exact n6981_0_0j8
  · exact n6981_0_0j9
  · exact n6981_0_0j10
private theorem n6982_0_0j0 : SpanFeatureComponent (atomOwner ⟨6982,by decide⟩) 131 (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) (⟨464695561,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6982_0_0v (by simp) n6982_0_0t0
private theorem n6982_0_0j1 : SpanFeatureComponent (atomOwner ⟨6982,by decide⟩) 131 (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) (⟨464695561,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6982_0_0v (by simp) n6982_0_0t1
private theorem n6982_0_0j2 : SpanFeatureComponent (atomOwner ⟨6982,by decide⟩) 131 (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) (⟨464695561,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6982_0_0v (by simp) n6982_0_0t2
private theorem n6982_0_0j3 : SpanFeatureComponent (atomOwner ⟨6982,by decide⟩) 131 (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) (⟨464695561,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6982_0_0v (by simp) n6982_0_0t3
private theorem n6982_0_0j5 : SpanFeatureComponent (atomOwner ⟨6982,by decide⟩) 131 (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) (⟨464695561,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6982_0_0v (by simp) n6982_0_0t5
private theorem n6982_0_0j6 : SpanFeatureComponent (atomOwner ⟨6982,by decide⟩) 131 (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) (⟨464695561,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6982_0_0v (fun _ => activeSpan131) n6982_0_0t6
private theorem n6982_0_0j7 : SpanFeatureComponent (atomOwner ⟨6982,by decide⟩) 131 (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) (⟨464695561,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6982_0_0v (by simp) n6982_0_0t7
private theorem n6982_0_0j8 : SpanFeatureComponent (atomOwner ⟨6982,by decide⟩) 131 (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) (⟨464695561,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6982_0_0v (by simp) n6982_0_0t8
private theorem n6982_0_0j9 : SpanFeatureComponent (atomOwner ⟨6982,by decide⟩) 131 (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) (⟨464695561,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6982_0_0v (by simp) n6982_0_0t9
private theorem n6982_0_0j4 : SpanFeatureComponent (atomOwner ⟨6982,by decide⟩) 131 (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) (⟨464695561,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6982_valid endpointValue6983_valid endpointPass6982_4
private theorem n6982_0_0j10 : SpanFeatureComponent (atomOwner ⟨6982,by decide⟩) 131 (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) (⟨464695561,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6982_valid endpointValue6983_valid endpointPass6982_10
theorem atomReplay6982 : Numerics.SpanFeatureBounds (atomOwner ⟨6982,by decide⟩) (atomSpan ⟨6982,by decide⟩) (atomLeft ⟨6982,by decide⟩) (atomRight ⟨6982,by decide⟩) := by
  have hs : atomSpan ⟨6982,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6982,by decide⟩ = (⟨29740103837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6982,by decide⟩ = (⟨464695561,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6982_0_0j0
  · exact n6982_0_0j1
  · exact n6982_0_0j2
  · exact n6982_0_0j3
  · exact n6982_0_0j4
  · exact n6982_0_0j5
  · exact n6982_0_0j6
  · exact n6982_0_0j7
  · exact n6982_0_0j8
  · exact n6982_0_0j9
  · exact n6982_0_0j10
private theorem n6983_0_0j0 : SpanFeatureComponent (atomOwner ⟨6983,by decide⟩) 131 (⟨464695561,707788800,by decide,by decide⟩ : ℚ) (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6983_0_0v (by simp) n6983_0_0t0
private theorem n6983_0_0j1 : SpanFeatureComponent (atomOwner ⟨6983,by decide⟩) 131 (⟨464695561,707788800,by decide,by decide⟩ : ℚ) (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6983_0_0v (by simp) n6983_0_0t1
private theorem n6983_0_0j2 : SpanFeatureComponent (atomOwner ⟨6983,by decide⟩) 131 (⟨464695561,707788800,by decide,by decide⟩ : ℚ) (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6983_0_0v (by simp) n6983_0_0t2
private theorem n6983_0_0j3 : SpanFeatureComponent (atomOwner ⟨6983,by decide⟩) 131 (⟨464695561,707788800,by decide,by decide⟩ : ℚ) (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6983_0_0v (by simp) n6983_0_0t3
private theorem n6983_0_0j5 : SpanFeatureComponent (atomOwner ⟨6983,by decide⟩) 131 (⟨464695561,707788800,by decide,by decide⟩ : ℚ) (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6983_0_0v (by simp) n6983_0_0t5
private theorem n6983_0_0j6 : SpanFeatureComponent (atomOwner ⟨6983,by decide⟩) 131 (⟨464695561,707788800,by decide,by decide⟩ : ℚ) (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6983_0_0v (fun _ => activeSpan131) n6983_0_0t6
private theorem n6983_0_0j7 : SpanFeatureComponent (atomOwner ⟨6983,by decide⟩) 131 (⟨464695561,707788800,by decide,by decide⟩ : ℚ) (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6983_0_0v (by simp) n6983_0_0t7
private theorem n6983_0_0j8 : SpanFeatureComponent (atomOwner ⟨6983,by decide⟩) 131 (⟨464695561,707788800,by decide,by decide⟩ : ℚ) (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6983_0_0v (by simp) n6983_0_0t8
private theorem n6983_0_0j9 : SpanFeatureComponent (atomOwner ⟨6983,by decide⟩) 131 (⟨464695561,707788800,by decide,by decide⟩ : ℚ) (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6983_0_0v (by simp) n6983_0_0t9
private theorem n6983_0_0j4 : SpanFeatureComponent (atomOwner ⟨6983,by decide⟩) 131 (⟨464695561,707788800,by decide,by decide⟩ : ℚ) (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6983_valid endpointValue6984_valid endpointPass6983_4
private theorem n6983_0_0j10 : SpanFeatureComponent (atomOwner ⟨6983,by decide⟩) 131 (⟨464695561,707788800,by decide,by decide⟩ : ℚ) (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6983_valid endpointValue6984_valid endpointPass6983_10
theorem atomReplay6983 : Numerics.SpanFeatureBounds (atomOwner ⟨6983,by decide⟩) (atomSpan ⟨6983,by decide⟩) (atomLeft ⟨6983,by decide⟩) (atomRight ⟨6983,by decide⟩) := by
  have hs : atomSpan ⟨6983,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6983,by decide⟩ = (⟨464695561,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6983,by decide⟩ = (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6983_0_0j0
  · exact n6983_0_0j1
  · exact n6983_0_0j2
  · exact n6983_0_0j3
  · exact n6983_0_0j4
  · exact n6983_0_0j5
  · exact n6983_0_0j6
  · exact n6983_0_0j7
  · exact n6983_0_0j8
  · exact n6983_0_0j9
  · exact n6983_0_0j10
private theorem n6984_0_0j0 : SpanFeatureComponent (atomOwner ⟨6984,by decide⟩) 131 (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6984_0_0v (by simp) n6984_0_0t0
private theorem n6984_0_0j1 : SpanFeatureComponent (atomOwner ⟨6984,by decide⟩) 131 (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6984_0_0v (by simp) n6984_0_0t1
private theorem n6984_0_0j2 : SpanFeatureComponent (atomOwner ⟨6984,by decide⟩) 131 (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6984_0_0v (by simp) n6984_0_0t2
private theorem n6984_0_0j3 : SpanFeatureComponent (atomOwner ⟨6984,by decide⟩) 131 (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6984_0_0v (by simp) n6984_0_0t3
private theorem n6984_0_0j5 : SpanFeatureComponent (atomOwner ⟨6984,by decide⟩) 131 (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6984_0_0v (by simp) n6984_0_0t5
private theorem n6984_0_0j6 : SpanFeatureComponent (atomOwner ⟨6984,by decide⟩) 131 (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6984_0_0v (fun _ => activeSpan131) n6984_0_0t6
private theorem n6984_0_0j7 : SpanFeatureComponent (atomOwner ⟨6984,by decide⟩) 131 (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6984_0_0v (by simp) n6984_0_0t7
private theorem n6984_0_0j8 : SpanFeatureComponent (atomOwner ⟨6984,by decide⟩) 131 (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6984_0_0v (by simp) n6984_0_0t8
private theorem n6984_0_0j9 : SpanFeatureComponent (atomOwner ⟨6984,by decide⟩) 131 (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6984_0_0v (by simp) n6984_0_0t9
private theorem n6984_0_0j4 : SpanFeatureComponent (atomOwner ⟨6984,by decide⟩) 131 (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6984_valid endpointValue6985_valid endpointPass6984_4
private theorem n6984_0_0j10 : SpanFeatureComponent (atomOwner ⟨6984,by decide⟩) 131 (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6984_valid endpointValue6985_valid endpointPass6984_10
theorem atomReplay6984 : Numerics.SpanFeatureBounds (atomOwner ⟨6984,by decide⟩) (atomSpan ⟨6984,by decide⟩) (atomLeft ⟨6984,by decide⟩) (atomRight ⟨6984,by decide⟩) := by
  have hs : atomSpan ⟨6984,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6984,by decide⟩ = (⟨1101515873,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6984,by decide⟩ = (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6984_0_0j0
  · exact n6984_0_0j1
  · exact n6984_0_0j2
  · exact n6984_0_0j3
  · exact n6984_0_0j4
  · exact n6984_0_0j5
  · exact n6984_0_0j6
  · exact n6984_0_0j7
  · exact n6984_0_0j8
  · exact n6984_0_0j9
  · exact n6984_0_0j10
private theorem n6985_0_0j0 : SpanFeatureComponent (atomOwner ⟨6985,by decide⟩) 131 (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6985_0_0v (by simp) n6985_0_0t0
private theorem n6985_0_0j1 : SpanFeatureComponent (atomOwner ⟨6985,by decide⟩) 131 (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6985_0_0v (by simp) n6985_0_0t1
private theorem n6985_0_0j2 : SpanFeatureComponent (atomOwner ⟨6985,by decide⟩) 131 (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6985_0_0v (by simp) n6985_0_0t2
private theorem n6985_0_0j3 : SpanFeatureComponent (atomOwner ⟨6985,by decide⟩) 131 (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6985_0_0v (by simp) n6985_0_0t3
private theorem n6985_0_0j5 : SpanFeatureComponent (atomOwner ⟨6985,by decide⟩) 131 (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6985_0_0v (by simp) n6985_0_0t5
private theorem n6985_0_0j6 : SpanFeatureComponent (atomOwner ⟨6985,by decide⟩) 131 (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6985_0_0v (fun _ => activeSpan131) n6985_0_0t6
private theorem n6985_0_0j7 : SpanFeatureComponent (atomOwner ⟨6985,by decide⟩) 131 (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6985_0_0v (by simp) n6985_0_0t7
private theorem n6985_0_0j8 : SpanFeatureComponent (atomOwner ⟨6985,by decide⟩) 131 (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6985_0_0v (by simp) n6985_0_0t8
private theorem n6985_0_0j9 : SpanFeatureComponent (atomOwner ⟨6985,by decide⟩) 131 (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6985_0_0v (by simp) n6985_0_0t9
private theorem n6985_0_0j4 : SpanFeatureComponent (atomOwner ⟨6985,by decide⟩) 131 (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6985_valid endpointValue6986_valid endpointPass6985_4
private theorem n6985_0_0j10 : SpanFeatureComponent (atomOwner ⟨6985,by decide⟩) 131 (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6985_valid endpointValue6986_valid endpointPass6985_10
theorem atomReplay6985 : Numerics.SpanFeatureBounds (atomOwner ⟨6985,by decide⟩) (atomSpan ⟨6985,by decide⟩) (atomLeft ⟨6985,by decide⟩) (atomRight ⟨6985,by decide⟩) := by
  have hs : atomSpan ⟨6985,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6985,by decide⟩ = (⟨3717667729,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6985,by decide⟩ = (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6985_0_0j0
  · exact n6985_0_0j1
  · exact n6985_0_0j2
  · exact n6985_0_0j3
  · exact n6985_0_0j4
  · exact n6985_0_0j5
  · exact n6985_0_0j6
  · exact n6985_0_0j7
  · exact n6985_0_0j8
  · exact n6985_0_0j9
  · exact n6985_0_0j10
private theorem n6986_0_0j0 : SpanFeatureComponent (atomOwner ⟨6986,by decide⟩) 131 (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) (⟨33617,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6986_0_0v (by simp) n6986_0_0t0
private theorem n6986_0_0j1 : SpanFeatureComponent (atomOwner ⟨6986,by decide⟩) 131 (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) (⟨33617,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6986_0_0v (by simp) n6986_0_0t1
private theorem n6986_0_0j2 : SpanFeatureComponent (atomOwner ⟨6986,by decide⟩) 131 (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) (⟨33617,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6986_0_0v (by simp) n6986_0_0t2
private theorem n6986_0_0j3 : SpanFeatureComponent (atomOwner ⟨6986,by decide⟩) 131 (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) (⟨33617,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6986_0_0v (by simp) n6986_0_0t3
private theorem n6986_0_0j5 : SpanFeatureComponent (atomOwner ⟨6986,by decide⟩) 131 (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) (⟨33617,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6986_0_0v (by simp) n6986_0_0t5
private theorem n6986_0_0j6 : SpanFeatureComponent (atomOwner ⟨6986,by decide⟩) 131 (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) (⟨33617,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6986_0_0v (fun _ => activeSpan131) n6986_0_0t6
private theorem n6986_0_0j7 : SpanFeatureComponent (atomOwner ⟨6986,by decide⟩) 131 (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) (⟨33617,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6986_0_0v (by simp) n6986_0_0t7
private theorem n6986_0_0j8 : SpanFeatureComponent (atomOwner ⟨6986,by decide⟩) 131 (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) (⟨33617,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6986_0_0v (by simp) n6986_0_0t8
private theorem n6986_0_0j9 : SpanFeatureComponent (atomOwner ⟨6986,by decide⟩) 131 (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) (⟨33617,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6986_0_0v (by simp) n6986_0_0t9
private theorem n6986_0_0j4 : SpanFeatureComponent (atomOwner ⟨6986,by decide⟩) 131 (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) (⟨33617,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6986_valid endpointValue6987_valid endpointPass6986_4
private theorem n6986_0_0j10 : SpanFeatureComponent (atomOwner ⟨6986,by decide⟩) 131 (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) (⟨33617,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6986_valid endpointValue6987_valid endpointPass6986_10
theorem atomReplay6986 : Numerics.SpanFeatureBounds (atomOwner ⟨6986,by decide⟩) (atomSpan ⟨6986,by decide⟩) (atomLeft ⟨6986,by decide⟩) (atomRight ⟨6986,by decide⟩) := by
  have hs : atomSpan ⟨6986,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6986,by decide⟩ = (⟨29741755681,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6986,by decide⟩ = (⟨33617,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6986_0_0j0
  · exact n6986_0_0j1
  · exact n6986_0_0j2
  · exact n6986_0_0j3
  · exact n6986_0_0j4
  · exact n6986_0_0j5
  · exact n6986_0_0j6
  · exact n6986_0_0j7
  · exact n6986_0_0j8
  · exact n6986_0_0j9
  · exact n6986_0_0j10
private theorem n6987_0_0j0 : SpanFeatureComponent (atomOwner ⟨6987,by decide⟩) 131 (⟨33617,51200,by decide,by decide⟩ : ℚ) (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6987_0_0v (by simp) n6987_0_0t0
private theorem n6987_0_0j1 : SpanFeatureComponent (atomOwner ⟨6987,by decide⟩) 131 (⟨33617,51200,by decide,by decide⟩ : ℚ) (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6987_0_0v (by simp) n6987_0_0t1
private theorem n6987_0_0j2 : SpanFeatureComponent (atomOwner ⟨6987,by decide⟩) 131 (⟨33617,51200,by decide,by decide⟩ : ℚ) (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6987_0_0v (by simp) n6987_0_0t2
private theorem n6987_0_0j3 : SpanFeatureComponent (atomOwner ⟨6987,by decide⟩) 131 (⟨33617,51200,by decide,by decide⟩ : ℚ) (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6987_0_0v (by simp) n6987_0_0t3
private theorem n6987_0_0j5 : SpanFeatureComponent (atomOwner ⟨6987,by decide⟩) 131 (⟨33617,51200,by decide,by decide⟩ : ℚ) (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6987_0_0v (by simp) n6987_0_0t5
private theorem n6987_0_0j6 : SpanFeatureComponent (atomOwner ⟨6987,by decide⟩) 131 (⟨33617,51200,by decide,by decide⟩ : ℚ) (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6987_0_0v (fun _ => activeSpan131) n6987_0_0t6
private theorem n6987_0_0j7 : SpanFeatureComponent (atomOwner ⟨6987,by decide⟩) 131 (⟨33617,51200,by decide,by decide⟩ : ℚ) (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6987_0_0v (by simp) n6987_0_0t7
private theorem n6987_0_0j8 : SpanFeatureComponent (atomOwner ⟨6987,by decide⟩) 131 (⟨33617,51200,by decide,by decide⟩ : ℚ) (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6987_0_0v (by simp) n6987_0_0t8
private theorem n6987_0_0j9 : SpanFeatureComponent (atomOwner ⟨6987,by decide⟩) 131 (⟨33617,51200,by decide,by decide⟩ : ℚ) (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6987_0_0v (by simp) n6987_0_0t9
private theorem n6987_0_0j4 : SpanFeatureComponent (atomOwner ⟨6987,by decide⟩) 131 (⟨33617,51200,by decide,by decide⟩ : ℚ) (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6987_valid endpointValue6988_valid endpointPass6987_4
private theorem n6987_0_0j10 : SpanFeatureComponent (atomOwner ⟨6987,by decide⟩) 131 (⟨33617,51200,by decide,by decide⟩ : ℚ) (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6987_valid endpointValue6988_valid endpointPass6987_10
theorem atomReplay6987 : Numerics.SpanFeatureBounds (atomOwner ⟨6987,by decide⟩) (atomSpan ⟨6987,by decide⟩) (atomLeft ⟨6987,by decide⟩) (atomRight ⟨6987,by decide⟩) := by
  have hs : atomSpan ⟨6987,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6987,by decide⟩ = (⟨33617,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6987,by decide⟩ = (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6987_0_0j0
  · exact n6987_0_0j1
  · exact n6987_0_0j2
  · exact n6987_0_0j3
  · exact n6987_0_0j4
  · exact n6987_0_0j5
  · exact n6987_0_0j6
  · exact n6987_0_0j7
  · exact n6987_0_0j8
  · exact n6987_0_0j9
  · exact n6987_0_0j10
private theorem n6988_0_0j0 : SpanFeatureComponent (atomOwner ⟨6988,by decide⟩) 131 (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6988_0_0v (by simp) n6988_0_0t0
private theorem n6988_0_0j1 : SpanFeatureComponent (atomOwner ⟨6988,by decide⟩) 131 (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6988_0_0v (by simp) n6988_0_0t1
private theorem n6988_0_0j2 : SpanFeatureComponent (atomOwner ⟨6988,by decide⟩) 131 (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6988_0_0v (by simp) n6988_0_0t2
private theorem n6988_0_0j3 : SpanFeatureComponent (atomOwner ⟨6988,by decide⟩) 131 (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6988_0_0v (by simp) n6988_0_0t3
private theorem n6988_0_0j5 : SpanFeatureComponent (atomOwner ⟨6988,by decide⟩) 131 (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6988_0_0v (by simp) n6988_0_0t5
private theorem n6988_0_0j6 : SpanFeatureComponent (atomOwner ⟨6988,by decide⟩) 131 (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6988_0_0v (fun _ => activeSpan131) n6988_0_0t6
private theorem n6988_0_0j7 : SpanFeatureComponent (atomOwner ⟨6988,by decide⟩) 131 (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6988_0_0v (by simp) n6988_0_0t7
private theorem n6988_0_0j8 : SpanFeatureComponent (atomOwner ⟨6988,by decide⟩) 131 (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6988_0_0v (by simp) n6988_0_0t8
private theorem n6988_0_0j9 : SpanFeatureComponent (atomOwner ⟨6988,by decide⟩) 131 (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6988_0_0v (by simp) n6988_0_0t9
private theorem n6988_0_0j4 : SpanFeatureComponent (atomOwner ⟨6988,by decide⟩) 131 (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6988_valid endpointValue6989_valid endpointPass6988_4
private theorem n6988_0_0j10 : SpanFeatureComponent (atomOwner ⟨6988,by decide⟩) 131 (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6988_valid endpointValue6989_valid endpointPass6988_10
theorem atomReplay6988 : Numerics.SpanFeatureBounds (atomOwner ⟨6988,by decide⟩) (atomSpan ⟨6988,by decide⟩) (atomLeft ⟨6988,by decide⟩) (atomRight ⟨6988,by decide⟩) := by
  have hs : atomSpan ⟨6988,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6988,by decide⟩ = (⟨29742585119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6988,by decide⟩ = (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6988_0_0j0
  · exact n6988_0_0j1
  · exact n6988_0_0j2
  · exact n6988_0_0j3
  · exact n6988_0_0j4
  · exact n6988_0_0j5
  · exact n6988_0_0j6
  · exact n6988_0_0j7
  · exact n6988_0_0j8
  · exact n6988_0_0j9
  · exact n6988_0_0j10
private theorem n6989_0_0j0 : SpanFeatureComponent (atomOwner ⟨6989,by decide⟩) 131 (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6989_0_0v (by simp) n6989_0_0t0
private theorem n6989_0_0j1 : SpanFeatureComponent (atomOwner ⟨6989,by decide⟩) 131 (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6989_0_0v (by simp) n6989_0_0t1
private theorem n6989_0_0j2 : SpanFeatureComponent (atomOwner ⟨6989,by decide⟩) 131 (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6989_0_0v (by simp) n6989_0_0t2
private theorem n6989_0_0j3 : SpanFeatureComponent (atomOwner ⟨6989,by decide⟩) 131 (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6989_0_0v (by simp) n6989_0_0t3
private theorem n6989_0_0j5 : SpanFeatureComponent (atomOwner ⟨6989,by decide⟩) 131 (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6989_0_0v (by simp) n6989_0_0t5
private theorem n6989_0_0j6 : SpanFeatureComponent (atomOwner ⟨6989,by decide⟩) 131 (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6989_0_0v (fun _ => activeSpan131) n6989_0_0t6
private theorem n6989_0_0j7 : SpanFeatureComponent (atomOwner ⟨6989,by decide⟩) 131 (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6989_0_0v (by simp) n6989_0_0t7
private theorem n6989_0_0j8 : SpanFeatureComponent (atomOwner ⟨6989,by decide⟩) 131 (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6989_0_0v (by simp) n6989_0_0t8
private theorem n6989_0_0j9 : SpanFeatureComponent (atomOwner ⟨6989,by decide⟩) 131 (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6989_0_0v (by simp) n6989_0_0t9
private theorem n6989_0_0j4 : SpanFeatureComponent (atomOwner ⟨6989,by decide⟩) 131 (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6989_valid endpointValue6990_valid endpointPass6989_4
private theorem n6989_0_0j10 : SpanFeatureComponent (atomOwner ⟨6989,by decide⟩) 131 (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6989_valid endpointValue6990_valid endpointPass6989_10
theorem atomReplay6989 : Numerics.SpanFeatureBounds (atomOwner ⟨6989,by decide⟩) (atomSpan ⟨6989,by decide⟩) (atomLeft ⟨6989,by decide⟩) (atomRight ⟨6989,by decide⟩) := by
  have hs : atomSpan ⟨6989,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6989,by decide⟩ = (⟨3717875087,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6989,by decide⟩ = (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6989_0_0j0
  · exact n6989_0_0j1
  · exact n6989_0_0j2
  · exact n6989_0_0j3
  · exact n6989_0_0j4
  · exact n6989_0_0j5
  · exact n6989_0_0j6
  · exact n6989_0_0j7
  · exact n6989_0_0j8
  · exact n6989_0_0j9
  · exact n6989_0_0j10
private theorem n6990_0_0j0 : SpanFeatureComponent (atomOwner ⟨6990,by decide⟩) 131 (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) (⟨464747399,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6990_0_0v (by simp) n6990_0_0t0
private theorem n6990_0_0j1 : SpanFeatureComponent (atomOwner ⟨6990,by decide⟩) 131 (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) (⟨464747399,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6990_0_0v (by simp) n6990_0_0t1
private theorem n6990_0_0j2 : SpanFeatureComponent (atomOwner ⟨6990,by decide⟩) 131 (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) (⟨464747399,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6990_0_0v (by simp) n6990_0_0t2
private theorem n6990_0_0j3 : SpanFeatureComponent (atomOwner ⟨6990,by decide⟩) 131 (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) (⟨464747399,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6990_0_0v (by simp) n6990_0_0t3
private theorem n6990_0_0j5 : SpanFeatureComponent (atomOwner ⟨6990,by decide⟩) 131 (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) (⟨464747399,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6990_0_0v (by simp) n6990_0_0t5
private theorem n6990_0_0j6 : SpanFeatureComponent (atomOwner ⟨6990,by decide⟩) 131 (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) (⟨464747399,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6990_0_0v (fun _ => activeSpan131) n6990_0_0t6
private theorem n6990_0_0j7 : SpanFeatureComponent (atomOwner ⟨6990,by decide⟩) 131 (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) (⟨464747399,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6990_0_0v (by simp) n6990_0_0t7
private theorem n6990_0_0j8 : SpanFeatureComponent (atomOwner ⟨6990,by decide⟩) 131 (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) (⟨464747399,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6990_0_0v (by simp) n6990_0_0t8
private theorem n6990_0_0j9 : SpanFeatureComponent (atomOwner ⟨6990,by decide⟩) 131 (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) (⟨464747399,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6990_0_0v (by simp) n6990_0_0t9
private theorem n6990_0_0j4 : SpanFeatureComponent (atomOwner ⟨6990,by decide⟩) 131 (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) (⟨464747399,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6990_valid endpointValue6991_valid endpointPass6990_4
private theorem n6990_0_0j10 : SpanFeatureComponent (atomOwner ⟨6990,by decide⟩) 131 (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) (⟨464747399,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6990_valid endpointValue6991_valid endpointPass6990_10
theorem atomReplay6990 : Numerics.SpanFeatureBounds (atomOwner ⟨6990,by decide⟩) (atomSpan ⟨6990,by decide⟩) (atomLeft ⟨6990,by decide⟩) (atomRight ⟨6990,by decide⟩) := by
  have hs : atomSpan ⟨6990,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6990,by decide⟩ = (⟨1101608031,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6990,by decide⟩ = (⟨464747399,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6990_0_0j0
  · exact n6990_0_0j1
  · exact n6990_0_0j2
  · exact n6990_0_0j3
  · exact n6990_0_0j4
  · exact n6990_0_0j5
  · exact n6990_0_0j6
  · exact n6990_0_0j7
  · exact n6990_0_0j8
  · exact n6990_0_0j9
  · exact n6990_0_0j10
private theorem n6991_0_0j0 : SpanFeatureComponent (atomOwner ⟨6991,by decide⟩) 131 (⟨464747399,707788800,by decide,by decide⟩ : ℚ) (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6991_0_0v (by simp) n6991_0_0t0
private theorem n6991_0_0j1 : SpanFeatureComponent (atomOwner ⟨6991,by decide⟩) 131 (⟨464747399,707788800,by decide,by decide⟩ : ℚ) (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6991_0_0v (by simp) n6991_0_0t1
private theorem n6991_0_0j2 : SpanFeatureComponent (atomOwner ⟨6991,by decide⟩) 131 (⟨464747399,707788800,by decide,by decide⟩ : ℚ) (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6991_0_0v (by simp) n6991_0_0t2
private theorem n6991_0_0j3 : SpanFeatureComponent (atomOwner ⟨6991,by decide⟩) 131 (⟨464747399,707788800,by decide,by decide⟩ : ℚ) (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6991_0_0v (by simp) n6991_0_0t3
private theorem n6991_0_0j5 : SpanFeatureComponent (atomOwner ⟨6991,by decide⟩) 131 (⟨464747399,707788800,by decide,by decide⟩ : ℚ) (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6991_0_0v (by simp) n6991_0_0t5
private theorem n6991_0_0j6 : SpanFeatureComponent (atomOwner ⟨6991,by decide⟩) 131 (⟨464747399,707788800,by decide,by decide⟩ : ℚ) (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6991_0_0v (fun _ => activeSpan131) n6991_0_0t6
private theorem n6991_0_0j7 : SpanFeatureComponent (atomOwner ⟨6991,by decide⟩) 131 (⟨464747399,707788800,by decide,by decide⟩ : ℚ) (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6991_0_0v (by simp) n6991_0_0t7
private theorem n6991_0_0j8 : SpanFeatureComponent (atomOwner ⟨6991,by decide⟩) 131 (⟨464747399,707788800,by decide,by decide⟩ : ℚ) (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6991_0_0v (by simp) n6991_0_0t8
private theorem n6991_0_0j9 : SpanFeatureComponent (atomOwner ⟨6991,by decide⟩) 131 (⟨464747399,707788800,by decide,by decide⟩ : ℚ) (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6991_0_0v (by simp) n6991_0_0t9
private theorem n6991_0_0j4 : SpanFeatureComponent (atomOwner ⟨6991,by decide⟩) 131 (⟨464747399,707788800,by decide,by decide⟩ : ℚ) (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6991_valid endpointValue6992_valid endpointPass6991_4
private theorem n6991_0_0j10 : SpanFeatureComponent (atomOwner ⟨6991,by decide⟩) 131 (⟨464747399,707788800,by decide,by decide⟩ : ℚ) (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6991_valid endpointValue6992_valid endpointPass6991_10
theorem atomReplay6991 : Numerics.SpanFeatureBounds (atomOwner ⟨6991,by decide⟩) (atomSpan ⟨6991,by decide⟩) (atomLeft ⟨6991,by decide⟩) (atomRight ⟨6991,by decide⟩) := by
  have hs : atomSpan ⟨6991,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6991,by decide⟩ = (⟨464747399,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6991,by decide⟩ = (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6991_0_0j0
  · exact n6991_0_0j1
  · exact n6991_0_0j2
  · exact n6991_0_0j3
  · exact n6991_0_0j4
  · exact n6991_0_0j5
  · exact n6991_0_0j6
  · exact n6991_0_0j7
  · exact n6991_0_0j8
  · exact n6991_0_0j9
  · exact n6991_0_0j10
private theorem n6992_0_0j0 : SpanFeatureComponent (atomOwner ⟨6992,by decide⟩) 131 (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) (⟨137706799,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6992_0_0v (by simp) n6992_0_0t0
private theorem n6992_0_0j1 : SpanFeatureComponent (atomOwner ⟨6992,by decide⟩) 131 (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) (⟨137706799,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6992_0_0v (by simp) n6992_0_0t1
private theorem n6992_0_0j2 : SpanFeatureComponent (atomOwner ⟨6992,by decide⟩) 131 (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) (⟨137706799,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6992_0_0v (by simp) n6992_0_0t2
private theorem n6992_0_0j3 : SpanFeatureComponent (atomOwner ⟨6992,by decide⟩) 131 (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) (⟨137706799,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6992_0_0v (by simp) n6992_0_0t3
private theorem n6992_0_0j5 : SpanFeatureComponent (atomOwner ⟨6992,by decide⟩) 131 (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) (⟨137706799,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6992_0_0v (by simp) n6992_0_0t5
private theorem n6992_0_0j6 : SpanFeatureComponent (atomOwner ⟨6992,by decide⟩) 131 (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) (⟨137706799,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6992_0_0v (fun _ => activeSpan131) n6992_0_0t6
private theorem n6992_0_0j7 : SpanFeatureComponent (atomOwner ⟨6992,by decide⟩) 131 (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) (⟨137706799,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6992_0_0v (by simp) n6992_0_0t7
private theorem n6992_0_0j8 : SpanFeatureComponent (atomOwner ⟨6992,by decide⟩) 131 (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) (⟨137706799,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6992_0_0v (by simp) n6992_0_0t8
private theorem n6992_0_0j9 : SpanFeatureComponent (atomOwner ⟨6992,by decide⟩) 131 (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) (⟨137706799,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6992_0_0v (by simp) n6992_0_0t9
private theorem n6992_0_0j4 : SpanFeatureComponent (atomOwner ⟨6992,by decide⟩) 131 (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) (⟨137706799,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6992_valid endpointValue6993_valid endpointPass6992_4
private theorem n6992_0_0j10 : SpanFeatureComponent (atomOwner ⟨6992,by decide⟩) 131 (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) (⟨137706799,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6992_valid endpointValue6993_valid endpointPass6992_10
theorem atomReplay6992 : Numerics.SpanFeatureBounds (atomOwner ⟨6992,by decide⟩) (atomSpan ⟨6992,by decide⟩) (atomLeft ⟨6992,by decide⟩) (atomRight ⟨6992,by decide⟩) := by
  have hs : atomSpan ⟨6992,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6992,by decide⟩ = (⟨29744250787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6992,by decide⟩ = (⟨137706799,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6992_0_0j0
  · exact n6992_0_0j1
  · exact n6992_0_0j2
  · exact n6992_0_0j3
  · exact n6992_0_0j4
  · exact n6992_0_0j5
  · exact n6992_0_0j6
  · exact n6992_0_0j7
  · exact n6992_0_0j8
  · exact n6992_0_0j9
  · exact n6992_0_0j10
private theorem n6993_0_0j0 : SpanFeatureComponent (atomOwner ⟨6993,by decide⟩) 131 (⟨137706799,209715200,by decide,by decide⟩ : ℚ) (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6993_0_0v (by simp) n6993_0_0t0
private theorem n6993_0_0j1 : SpanFeatureComponent (atomOwner ⟨6993,by decide⟩) 131 (⟨137706799,209715200,by decide,by decide⟩ : ℚ) (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6993_0_0v (by simp) n6993_0_0t1
private theorem n6993_0_0j2 : SpanFeatureComponent (atomOwner ⟨6993,by decide⟩) 131 (⟨137706799,209715200,by decide,by decide⟩ : ℚ) (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6993_0_0v (by simp) n6993_0_0t2
private theorem n6993_0_0j3 : SpanFeatureComponent (atomOwner ⟨6993,by decide⟩) 131 (⟨137706799,209715200,by decide,by decide⟩ : ℚ) (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6993_0_0v (by simp) n6993_0_0t3
private theorem n6993_0_0j5 : SpanFeatureComponent (atomOwner ⟨6993,by decide⟩) 131 (⟨137706799,209715200,by decide,by decide⟩ : ℚ) (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6993_0_0v (by simp) n6993_0_0t5
private theorem n6993_0_0j6 : SpanFeatureComponent (atomOwner ⟨6993,by decide⟩) 131 (⟨137706799,209715200,by decide,by decide⟩ : ℚ) (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6993_0_0v (fun _ => activeSpan131) n6993_0_0t6
private theorem n6993_0_0j7 : SpanFeatureComponent (atomOwner ⟨6993,by decide⟩) 131 (⟨137706799,209715200,by decide,by decide⟩ : ℚ) (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6993_0_0v (by simp) n6993_0_0t7
private theorem n6993_0_0j8 : SpanFeatureComponent (atomOwner ⟨6993,by decide⟩) 131 (⟨137706799,209715200,by decide,by decide⟩ : ℚ) (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6993_0_0v (by simp) n6993_0_0t8
private theorem n6993_0_0j9 : SpanFeatureComponent (atomOwner ⟨6993,by decide⟩) 131 (⟨137706799,209715200,by decide,by decide⟩ : ℚ) (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6993_0_0v (by simp) n6993_0_0t9
private theorem n6993_0_0j4 : SpanFeatureComponent (atomOwner ⟨6993,by decide⟩) 131 (⟨137706799,209715200,by decide,by decide⟩ : ℚ) (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6993_valid endpointValue6994_valid endpointPass6993_4
private theorem n6993_0_0j10 : SpanFeatureComponent (atomOwner ⟨6993,by decide⟩) 131 (⟨137706799,209715200,by decide,by decide⟩ : ℚ) (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6993_valid endpointValue6994_valid endpointPass6993_10
theorem atomReplay6993 : Numerics.SpanFeatureBounds (atomOwner ⟨6993,by decide⟩) (atomSpan ⟨6993,by decide⟩) (atomLeft ⟨6993,by decide⟩) (atomRight ⟨6993,by decide⟩) := by
  have hs : atomSpan ⟨6993,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6993,by decide⟩ = (⟨137706799,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6993,by decide⟩ = (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6993_0_0j0
  · exact n6993_0_0j1
  · exact n6993_0_0j2
  · exact n6993_0_0j3
  · exact n6993_0_0j4
  · exact n6993_0_0j5
  · exact n6993_0_0j6
  · exact n6993_0_0j7
  · exact n6993_0_0j8
  · exact n6993_0_0j9
  · exact n6993_0_0j10
private theorem n6994_0_0j0 : SpanFeatureComponent (atomOwner ⟨6994,by decide⟩) 131 (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) (⟨58096691,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6994_0_0v (by simp) n6994_0_0t0
private theorem n6994_0_0j1 : SpanFeatureComponent (atomOwner ⟨6994,by decide⟩) 131 (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) (⟨58096691,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6994_0_0v (by simp) n6994_0_0t1
private theorem n6994_0_0j2 : SpanFeatureComponent (atomOwner ⟨6994,by decide⟩) 131 (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) (⟨58096691,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6994_0_0v (by simp) n6994_0_0t2
private theorem n6994_0_0j3 : SpanFeatureComponent (atomOwner ⟨6994,by decide⟩) 131 (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) (⟨58096691,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6994_0_0v (by simp) n6994_0_0t3
private theorem n6994_0_0j5 : SpanFeatureComponent (atomOwner ⟨6994,by decide⟩) 131 (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) (⟨58096691,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6994_0_0v (by simp) n6994_0_0t5
private theorem n6994_0_0j6 : SpanFeatureComponent (atomOwner ⟨6994,by decide⟩) 131 (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) (⟨58096691,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6994_0_0v (fun _ => activeSpan131) n6994_0_0t6
private theorem n6994_0_0j7 : SpanFeatureComponent (atomOwner ⟨6994,by decide⟩) 131 (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) (⟨58096691,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6994_0_0v (by simp) n6994_0_0t7
private theorem n6994_0_0j8 : SpanFeatureComponent (atomOwner ⟨6994,by decide⟩) 131 (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) (⟨58096691,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6994_0_0v (by simp) n6994_0_0t8
private theorem n6994_0_0j9 : SpanFeatureComponent (atomOwner ⟨6994,by decide⟩) 131 (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) (⟨58096691,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6994_0_0v (by simp) n6994_0_0t9
private theorem n6994_0_0j4 : SpanFeatureComponent (atomOwner ⟨6994,by decide⟩) 131 (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) (⟨58096691,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6994_valid endpointValue6995_valid endpointPass6994_4
private theorem n6994_0_0j10 : SpanFeatureComponent (atomOwner ⟨6994,by decide⟩) 131 (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) (⟨58096691,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6994_valid endpointValue6995_valid endpointPass6994_10
theorem atomReplay6994 : Numerics.SpanFeatureBounds (atomOwner ⟨6994,by decide⟩) (atomSpan ⟨6994,by decide⟩) (atomLeft ⟨6994,by decide⟩) (atomRight ⟨6994,by decide⟩) := by
  have hs : atomSpan ⟨6994,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6994,by decide⟩ = (⟨29745086921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6994,by decide⟩ = (⟨58096691,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6994_0_0j0
  · exact n6994_0_0j1
  · exact n6994_0_0j2
  · exact n6994_0_0j3
  · exact n6994_0_0j4
  · exact n6994_0_0j5
  · exact n6994_0_0j6
  · exact n6994_0_0j7
  · exact n6994_0_0j8
  · exact n6994_0_0j9
  · exact n6994_0_0j10
private theorem n6995_0_0j0 : SpanFeatureComponent (atomOwner ⟨6995,by decide⟩) 131 (⟨58096691,88473600,by decide,by decide⟩ : ℚ) (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6995_0_0v (by simp) n6995_0_0t0
private theorem n6995_0_0j1 : SpanFeatureComponent (atomOwner ⟨6995,by decide⟩) 131 (⟨58096691,88473600,by decide,by decide⟩ : ℚ) (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6995_0_0v (by simp) n6995_0_0t1
private theorem n6995_0_0j2 : SpanFeatureComponent (atomOwner ⟨6995,by decide⟩) 131 (⟨58096691,88473600,by decide,by decide⟩ : ℚ) (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6995_0_0v (by simp) n6995_0_0t2
private theorem n6995_0_0j3 : SpanFeatureComponent (atomOwner ⟨6995,by decide⟩) 131 (⟨58096691,88473600,by decide,by decide⟩ : ℚ) (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6995_0_0v (by simp) n6995_0_0t3
private theorem n6995_0_0j5 : SpanFeatureComponent (atomOwner ⟨6995,by decide⟩) 131 (⟨58096691,88473600,by decide,by decide⟩ : ℚ) (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6995_0_0v (by simp) n6995_0_0t5
private theorem n6995_0_0j6 : SpanFeatureComponent (atomOwner ⟨6995,by decide⟩) 131 (⟨58096691,88473600,by decide,by decide⟩ : ℚ) (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6995_0_0v (fun _ => activeSpan131) n6995_0_0t6
private theorem n6995_0_0j7 : SpanFeatureComponent (atomOwner ⟨6995,by decide⟩) 131 (⟨58096691,88473600,by decide,by decide⟩ : ℚ) (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6995_0_0v (by simp) n6995_0_0t7
private theorem n6995_0_0j8 : SpanFeatureComponent (atomOwner ⟨6995,by decide⟩) 131 (⟨58096691,88473600,by decide,by decide⟩ : ℚ) (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6995_0_0v (by simp) n6995_0_0t8
private theorem n6995_0_0j9 : SpanFeatureComponent (atomOwner ⟨6995,by decide⟩) 131 (⟨58096691,88473600,by decide,by decide⟩ : ℚ) (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6995_0_0v (by simp) n6995_0_0t9
private theorem n6995_0_0j4 : SpanFeatureComponent (atomOwner ⟨6995,by decide⟩) 131 (⟨58096691,88473600,by decide,by decide⟩ : ℚ) (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6995_valid endpointValue6996_valid endpointPass6995_4
private theorem n6995_0_0j10 : SpanFeatureComponent (atomOwner ⟨6995,by decide⟩) 131 (⟨58096691,88473600,by decide,by decide⟩ : ℚ) (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6995_valid endpointValue6996_valid endpointPass6995_10
theorem atomReplay6995 : Numerics.SpanFeatureBounds (atomOwner ⟨6995,by decide⟩) (atomSpan ⟨6995,by decide⟩) (atomLeft ⟨6995,by decide⟩) (atomRight ⟨6995,by decide⟩) := by
  have hs : atomSpan ⟨6995,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6995,by decide⟩ = (⟨58096691,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6995,by decide⟩ = (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6995_0_0j0
  · exact n6995_0_0j1
  · exact n6995_0_0j2
  · exact n6995_0_0j3
  · exact n6995_0_0j4
  · exact n6995_0_0j5
  · exact n6995_0_0j6
  · exact n6995_0_0j7
  · exact n6995_0_0j8
  · exact n6995_0_0j9
  · exact n6995_0_0j10
private theorem n6996_0_0j0 : SpanFeatureComponent (atomOwner ⟨6996,by decide⟩) 131 (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6996_0_0v (by simp) n6996_0_0t0
private theorem n6996_0_0j1 : SpanFeatureComponent (atomOwner ⟨6996,by decide⟩) 131 (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6996_0_0v (by simp) n6996_0_0t1
private theorem n6996_0_0j2 : SpanFeatureComponent (atomOwner ⟨6996,by decide⟩) 131 (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6996_0_0v (by simp) n6996_0_0t2
private theorem n6996_0_0j3 : SpanFeatureComponent (atomOwner ⟨6996,by decide⟩) 131 (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6996_0_0v (by simp) n6996_0_0t3
private theorem n6996_0_0j5 : SpanFeatureComponent (atomOwner ⟨6996,by decide⟩) 131 (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6996_0_0v (by simp) n6996_0_0t5
private theorem n6996_0_0j6 : SpanFeatureComponent (atomOwner ⟨6996,by decide⟩) 131 (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6996_0_0v (fun _ => activeSpan131) n6996_0_0t6
private theorem n6996_0_0j7 : SpanFeatureComponent (atomOwner ⟨6996,by decide⟩) 131 (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6996_0_0v (by simp) n6996_0_0t7
private theorem n6996_0_0j8 : SpanFeatureComponent (atomOwner ⟨6996,by decide⟩) 131 (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6996_0_0v (by simp) n6996_0_0t8
private theorem n6996_0_0j9 : SpanFeatureComponent (atomOwner ⟨6996,by decide⟩) 131 (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6996_0_0v (by simp) n6996_0_0t9
private theorem n6996_0_0j4 : SpanFeatureComponent (atomOwner ⟨6996,by decide⟩) 131 (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6996_valid endpointValue6997_valid endpointPass6996_4
private theorem n6996_0_0j10 : SpanFeatureComponent (atomOwner ⟨6996,by decide⟩) 131 (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6996_valid endpointValue6997_valid endpointPass6996_10
theorem atomReplay6996 : Numerics.SpanFeatureBounds (atomOwner ⟨6996,by decide⟩) (atomSpan ⟨6996,by decide⟩) (atomLeft ⟨6996,by decide⟩) (atomRight ⟨6996,by decide⟩) := by
  have hs : atomSpan ⟨6996,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6996,by decide⟩ = (⟨1101700933,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6996,by decide⟩ = (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6996_0_0j0
  · exact n6996_0_0j1
  · exact n6996_0_0j2
  · exact n6996_0_0j3
  · exact n6996_0_0j4
  · exact n6996_0_0j5
  · exact n6996_0_0j6
  · exact n6996_0_0j7
  · exact n6996_0_0j8
  · exact n6996_0_0j9
  · exact n6996_0_0j10
private theorem n6997_0_0j0 : SpanFeatureComponent (atomOwner ⟨6997,by decide⟩) 131 (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6997_0_0v (by simp) n6997_0_0t0
private theorem n6997_0_0j1 : SpanFeatureComponent (atomOwner ⟨6997,by decide⟩) 131 (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6997_0_0v (by simp) n6997_0_0t1
private theorem n6997_0_0j2 : SpanFeatureComponent (atomOwner ⟨6997,by decide⟩) 131 (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6997_0_0v (by simp) n6997_0_0t2
private theorem n6997_0_0j3 : SpanFeatureComponent (atomOwner ⟨6997,by decide⟩) 131 (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6997_0_0v (by simp) n6997_0_0t3
private theorem n6997_0_0j5 : SpanFeatureComponent (atomOwner ⟨6997,by decide⟩) 131 (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6997_0_0v (by simp) n6997_0_0t5
private theorem n6997_0_0j6 : SpanFeatureComponent (atomOwner ⟨6997,by decide⟩) 131 (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6997_0_0v (fun _ => activeSpan131) n6997_0_0t6
private theorem n6997_0_0j7 : SpanFeatureComponent (atomOwner ⟨6997,by decide⟩) 131 (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6997_0_0v (by simp) n6997_0_0t7
private theorem n6997_0_0j8 : SpanFeatureComponent (atomOwner ⟨6997,by decide⟩) 131 (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6997_0_0v (by simp) n6997_0_0t8
private theorem n6997_0_0j9 : SpanFeatureComponent (atomOwner ⟨6997,by decide⟩) 131 (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6997_0_0v (by simp) n6997_0_0t9
private theorem n6997_0_0j4 : SpanFeatureComponent (atomOwner ⟨6997,by decide⟩) 131 (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6997_valid endpointValue6998_valid endpointPass6997_4
private theorem n6997_0_0j10 : SpanFeatureComponent (atomOwner ⟨6997,by decide⟩) 131 (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6997_valid endpointValue6998_valid endpointPass6997_10
theorem atomReplay6997 : Numerics.SpanFeatureBounds (atomOwner ⟨6997,by decide⟩) (atomSpan ⟨6997,by decide⟩) (atomLeft ⟨6997,by decide⟩) (atomRight ⟨6997,by decide⟩) := by
  have hs : atomSpan ⟨6997,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6997,by decide⟩ = (⟨3718293139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6997,by decide⟩ = (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6997_0_0j0
  · exact n6997_0_0j1
  · exact n6997_0_0j2
  · exact n6997_0_0j3
  · exact n6997_0_0j4
  · exact n6997_0_0j5
  · exact n6997_0_0j6
  · exact n6997_0_0j7
  · exact n6997_0_0j8
  · exact n6997_0_0j9
  · exact n6997_0_0j10
private theorem n6998_0_0j0 : SpanFeatureComponent (atomOwner ⟨6998,by decide⟩) 131 (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) (⟨17214807,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6998_0_0v (by simp) n6998_0_0t0
private theorem n6998_0_0j1 : SpanFeatureComponent (atomOwner ⟨6998,by decide⟩) 131 (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) (⟨17214807,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6998_0_0v (by simp) n6998_0_0t1
private theorem n6998_0_0j2 : SpanFeatureComponent (atomOwner ⟨6998,by decide⟩) 131 (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) (⟨17214807,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6998_0_0v (by simp) n6998_0_0t2
private theorem n6998_0_0j3 : SpanFeatureComponent (atomOwner ⟨6998,by decide⟩) 131 (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) (⟨17214807,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6998_0_0v (by simp) n6998_0_0t3
private theorem n6998_0_0j5 : SpanFeatureComponent (atomOwner ⟨6998,by decide⟩) 131 (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) (⟨17214807,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6998_0_0v (by simp) n6998_0_0t5
private theorem n6998_0_0j6 : SpanFeatureComponent (atomOwner ⟨6998,by decide⟩) 131 (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) (⟨17214807,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6998_0_0v (fun _ => activeSpan131) n6998_0_0t6
private theorem n6998_0_0j7 : SpanFeatureComponent (atomOwner ⟨6998,by decide⟩) 131 (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) (⟨17214807,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6998_0_0v (by simp) n6998_0_0t7
private theorem n6998_0_0j8 : SpanFeatureComponent (atomOwner ⟨6998,by decide⟩) 131 (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) (⟨17214807,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6998_0_0v (by simp) n6998_0_0t8
private theorem n6998_0_0j9 : SpanFeatureComponent (atomOwner ⟨6998,by decide⟩) 131 (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) (⟨17214807,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6998_0_0v (by simp) n6998_0_0t9
private theorem n6998_0_0j4 : SpanFeatureComponent (atomOwner ⟨6998,by decide⟩) 131 (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) (⟨17214807,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6998_valid endpointValue6999_valid endpointPass6998_4
private theorem n6998_0_0j10 : SpanFeatureComponent (atomOwner ⟨6998,by decide⟩) 131 (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) (⟨17214807,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6998_valid endpointValue6999_valid endpointPass6998_10
theorem atomReplay6998 : Numerics.SpanFeatureBounds (atomOwner ⟨6998,by decide⟩) (atomSpan ⟨6998,by decide⟩) (atomLeft ⟨6998,by decide⟩) (atomRight ⟨6998,by decide⟩) := by
  have hs : atomSpan ⟨6998,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6998,by decide⟩ = (⟨29746765549,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6998,by decide⟩ = (⟨17214807,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6998_0_0j0
  · exact n6998_0_0j1
  · exact n6998_0_0j2
  · exact n6998_0_0j3
  · exact n6998_0_0j4
  · exact n6998_0_0j5
  · exact n6998_0_0j6
  · exact n6998_0_0j7
  · exact n6998_0_0j8
  · exact n6998_0_0j9
  · exact n6998_0_0j10
private theorem n6999_0_0j0 : SpanFeatureComponent (atomOwner ⟨6999,by decide⟩) 131 (⟨17214807,26214400,by decide,by decide⟩ : ℚ) (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6999_0_0v (by simp) n6999_0_0t0
private theorem n6999_0_0j1 : SpanFeatureComponent (atomOwner ⟨6999,by decide⟩) 131 (⟨17214807,26214400,by decide,by decide⟩ : ℚ) (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6999_0_0v (by simp) n6999_0_0t1
private theorem n6999_0_0j2 : SpanFeatureComponent (atomOwner ⟨6999,by decide⟩) 131 (⟨17214807,26214400,by decide,by decide⟩ : ℚ) (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6999_0_0v (by simp) n6999_0_0t2
private theorem n6999_0_0j3 : SpanFeatureComponent (atomOwner ⟨6999,by decide⟩) 131 (⟨17214807,26214400,by decide,by decide⟩ : ℚ) (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6999_0_0v (by simp) n6999_0_0t3
private theorem n6999_0_0j5 : SpanFeatureComponent (atomOwner ⟨6999,by decide⟩) 131 (⟨17214807,26214400,by decide,by decide⟩ : ℚ) (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6999_0_0v (by simp) n6999_0_0t5
private theorem n6999_0_0j6 : SpanFeatureComponent (atomOwner ⟨6999,by decide⟩) 131 (⟨17214807,26214400,by decide,by decide⟩ : ℚ) (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6999_0_0v (fun _ => activeSpan131) n6999_0_0t6
private theorem n6999_0_0j7 : SpanFeatureComponent (atomOwner ⟨6999,by decide⟩) 131 (⟨17214807,26214400,by decide,by decide⟩ : ℚ) (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6999_0_0v (by simp) n6999_0_0t7
private theorem n6999_0_0j8 : SpanFeatureComponent (atomOwner ⟨6999,by decide⟩) 131 (⟨17214807,26214400,by decide,by decide⟩ : ℚ) (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6999_0_0v (by simp) n6999_0_0t8
private theorem n6999_0_0j9 : SpanFeatureComponent (atomOwner ⟨6999,by decide⟩) 131 (⟨17214807,26214400,by decide,by decide⟩ : ℚ) (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6999_0_0v (by simp) n6999_0_0t9
private theorem n6999_0_0j4 : SpanFeatureComponent (atomOwner ⟨6999,by decide⟩) 131 (⟨17214807,26214400,by decide,by decide⟩ : ℚ) (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6999_valid endpointValue7000_valid endpointPass6999_4
private theorem n6999_0_0j10 : SpanFeatureComponent (atomOwner ⟨6999,by decide⟩) 131 (⟨17214807,26214400,by decide,by decide⟩ : ℚ) (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6999_valid endpointValue7000_valid endpointPass6999_10
theorem atomReplay6999 : Numerics.SpanFeatureBounds (atomOwner ⟨6999,by decide⟩) (atomSpan ⟨6999,by decide⟩) (atomLeft ⟨6999,by decide⟩) (atomRight ⟨6999,by decide⟩) := by
  have hs : atomSpan ⟨6999,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6999,by decide⟩ = (⟨17214807,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6999,by decide⟩ = (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6999_0_0j0
  · exact n6999_0_0j1
  · exact n6999_0_0j2
  · exact n6999_0_0j3
  · exact n6999_0_0j4
  · exact n6999_0_0j5
  · exact n6999_0_0j6
  · exact n6999_0_0j7
  · exact n6999_0_0j8
  · exact n6999_0_0j9
  · exact n6999_0_0j10
private theorem n7000_0_0j0 : SpanFeatureComponent (atomOwner ⟨7000,by decide⟩) 131 (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7000_0_0v (by simp) n7000_0_0t0
private theorem n7000_0_0j1 : SpanFeatureComponent (atomOwner ⟨7000,by decide⟩) 131 (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7000_0_0v (by simp) n7000_0_0t1
private theorem n7000_0_0j2 : SpanFeatureComponent (atomOwner ⟨7000,by decide⟩) 131 (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7000_0_0v (by simp) n7000_0_0t2
private theorem n7000_0_0j3 : SpanFeatureComponent (atomOwner ⟨7000,by decide⟩) 131 (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7000_0_0v (by simp) n7000_0_0t3
private theorem n7000_0_0j5 : SpanFeatureComponent (atomOwner ⟨7000,by decide⟩) 131 (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7000_0_0v (by simp) n7000_0_0t5
private theorem n7000_0_0j6 : SpanFeatureComponent (atomOwner ⟨7000,by decide⟩) 131 (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7000_0_0v (fun _ => activeSpan131) n7000_0_0t6
private theorem n7000_0_0j7 : SpanFeatureComponent (atomOwner ⟨7000,by decide⟩) 131 (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7000_0_0v (by simp) n7000_0_0t7
private theorem n7000_0_0j8 : SpanFeatureComponent (atomOwner ⟨7000,by decide⟩) 131 (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7000_0_0v (by simp) n7000_0_0t8
private theorem n7000_0_0j9 : SpanFeatureComponent (atomOwner ⟨7000,by decide⟩) 131 (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7000_0_0v (by simp) n7000_0_0t9
private theorem n7000_0_0j4 : SpanFeatureComponent (atomOwner ⟨7000,by decide⟩) 131 (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7000_valid endpointValue7001_valid endpointPass7000_4
private theorem n7000_0_0j10 : SpanFeatureComponent (atomOwner ⟨7000,by decide⟩) 131 (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7000_valid endpointValue7001_valid endpointPass7000_10
theorem atomReplay7000 : Numerics.SpanFeatureBounds (atomOwner ⟨7000,by decide⟩) (atomSpan ⟨7000,by decide⟩) (atomLeft ⟨7000,by decide⟩) (atomRight ⟨7000,by decide⟩) := by
  have hs : atomSpan ⟨7000,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7000,by decide⟩ = (⟨29747607947,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7000,by decide⟩ = (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7000_0_0j0
  · exact n7000_0_0j1
  · exact n7000_0_0j2
  · exact n7000_0_0j3
  · exact n7000_0_0j4
  · exact n7000_0_0j5
  · exact n7000_0_0j6
  · exact n7000_0_0j7
  · exact n7000_0_0j8
  · exact n7000_0_0j9
  · exact n7000_0_0j10
private theorem n7001_0_0j0 : SpanFeatureComponent (atomOwner ⟨7001,by decide⟩) 131 (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7001_0_0v (by simp) n7001_0_0t0
private theorem n7001_0_0j1 : SpanFeatureComponent (atomOwner ⟨7001,by decide⟩) 131 (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7001_0_0v (by simp) n7001_0_0t1
private theorem n7001_0_0j2 : SpanFeatureComponent (atomOwner ⟨7001,by decide⟩) 131 (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7001_0_0v (by simp) n7001_0_0t2
private theorem n7001_0_0j3 : SpanFeatureComponent (atomOwner ⟨7001,by decide⟩) 131 (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7001_0_0v (by simp) n7001_0_0t3
private theorem n7001_0_0j5 : SpanFeatureComponent (atomOwner ⟨7001,by decide⟩) 131 (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7001_0_0v (by simp) n7001_0_0t5
private theorem n7001_0_0j6 : SpanFeatureComponent (atomOwner ⟨7001,by decide⟩) 131 (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7001_0_0v (fun _ => activeSpan131) n7001_0_0t6
private theorem n7001_0_0j7 : SpanFeatureComponent (atomOwner ⟨7001,by decide⟩) 131 (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7001_0_0v (by simp) n7001_0_0t7
private theorem n7001_0_0j8 : SpanFeatureComponent (atomOwner ⟨7001,by decide⟩) 131 (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7001_0_0v (by simp) n7001_0_0t8
private theorem n7001_0_0j9 : SpanFeatureComponent (atomOwner ⟨7001,by decide⟩) 131 (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7001_0_0v (by simp) n7001_0_0t9
private theorem n7001_0_0j4 : SpanFeatureComponent (atomOwner ⟨7001,by decide⟩) 131 (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7001_valid endpointValue7002_valid endpointPass7001_4
private theorem n7001_0_0j10 : SpanFeatureComponent (atomOwner ⟨7001,by decide⟩) 131 (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7001_valid endpointValue7002_valid endpointPass7001_10
theorem atomReplay7001 : Numerics.SpanFeatureBounds (atomOwner ⟨7001,by decide⟩) (atomSpan ⟨7001,by decide⟩) (atomLeft ⟨7001,by decide⟩) (atomRight ⟨7001,by decide⟩) := by
  have hs : atomSpan ⟨7001,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7001,by decide⟩ = (⟨3718503737,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7001,by decide⟩ = (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7001_0_0j0
  · exact n7001_0_0j1
  · exact n7001_0_0j2
  · exact n7001_0_0j3
  · exact n7001_0_0j4
  · exact n7001_0_0j5
  · exact n7001_0_0j6
  · exact n7001_0_0j7
  · exact n7001_0_0j8
  · exact n7001_0_0j9
  · exact n7001_0_0j10
private theorem n7002_0_0j0 : SpanFeatureComponent (atomOwner ⟨7002,by decide⟩) 131 (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) (⟨7262909,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7002_0_0v (by simp) n7002_0_0t0
private theorem n7002_0_0j1 : SpanFeatureComponent (atomOwner ⟨7002,by decide⟩) 131 (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) (⟨7262909,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7002_0_0v (by simp) n7002_0_0t1
private theorem n7002_0_0j2 : SpanFeatureComponent (atomOwner ⟨7002,by decide⟩) 131 (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) (⟨7262909,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7002_0_0v (by simp) n7002_0_0t2
private theorem n7002_0_0j3 : SpanFeatureComponent (atomOwner ⟨7002,by decide⟩) 131 (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) (⟨7262909,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7002_0_0v (by simp) n7002_0_0t3
private theorem n7002_0_0j5 : SpanFeatureComponent (atomOwner ⟨7002,by decide⟩) 131 (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) (⟨7262909,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7002_0_0v (by simp) n7002_0_0t5
private theorem n7002_0_0j6 : SpanFeatureComponent (atomOwner ⟨7002,by decide⟩) 131 (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) (⟨7262909,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7002_0_0v (fun _ => activeSpan131) n7002_0_0t6
private theorem n7002_0_0j7 : SpanFeatureComponent (atomOwner ⟨7002,by decide⟩) 131 (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) (⟨7262909,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7002_0_0v (by simp) n7002_0_0t7
private theorem n7002_0_0j8 : SpanFeatureComponent (atomOwner ⟨7002,by decide⟩) 131 (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) (⟨7262909,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7002_0_0v (by simp) n7002_0_0t8
private theorem n7002_0_0j9 : SpanFeatureComponent (atomOwner ⟨7002,by decide⟩) 131 (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) (⟨7262909,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7002_0_0v (by simp) n7002_0_0t9
private theorem n7002_0_0j4 : SpanFeatureComponent (atomOwner ⟨7002,by decide⟩) 131 (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) (⟨7262909,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7002_valid endpointValue7003_valid endpointPass7002_4
private theorem n7002_0_0j10 : SpanFeatureComponent (atomOwner ⟨7002,by decide⟩) 131 (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) (⟨7262909,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7002_valid endpointValue7003_valid endpointPass7002_10
theorem atomReplay7002 : Numerics.SpanFeatureBounds (atomOwner ⟨7002,by decide⟩) (atomSpan ⟨7002,by decide⟩) (atomLeft ⟨7002,by decide⟩) (atomRight ⟨7002,by decide⟩) := by
  have hs : atomSpan ⟨7002,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7002,by decide⟩ = (⟨1101794531,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7002,by decide⟩ = (⟨7262909,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7002_0_0j0
  · exact n7002_0_0j1
  · exact n7002_0_0j2
  · exact n7002_0_0j3
  · exact n7002_0_0j4
  · exact n7002_0_0j5
  · exact n7002_0_0j6
  · exact n7002_0_0j7
  · exact n7002_0_0j8
  · exact n7002_0_0j9
  · exact n7002_0_0j10
private theorem n7003_0_0j0 : SpanFeatureComponent (atomOwner ⟨7003,by decide⟩) 131 (⟨7262909,11059200,by decide,by decide⟩ : ℚ) (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7003_0_0v (by simp) n7003_0_0t0
private theorem n7003_0_0j1 : SpanFeatureComponent (atomOwner ⟨7003,by decide⟩) 131 (⟨7262909,11059200,by decide,by decide⟩ : ℚ) (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7003_0_0v (by simp) n7003_0_0t1
private theorem n7003_0_0j2 : SpanFeatureComponent (atomOwner ⟨7003,by decide⟩) 131 (⟨7262909,11059200,by decide,by decide⟩ : ℚ) (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7003_0_0v (by simp) n7003_0_0t2
private theorem n7003_0_0j3 : SpanFeatureComponent (atomOwner ⟨7003,by decide⟩) 131 (⟨7262909,11059200,by decide,by decide⟩ : ℚ) (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7003_0_0v (by simp) n7003_0_0t3
private theorem n7003_0_0j5 : SpanFeatureComponent (atomOwner ⟨7003,by decide⟩) 131 (⟨7262909,11059200,by decide,by decide⟩ : ℚ) (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7003_0_0v (by simp) n7003_0_0t5
private theorem n7003_0_0j6 : SpanFeatureComponent (atomOwner ⟨7003,by decide⟩) 131 (⟨7262909,11059200,by decide,by decide⟩ : ℚ) (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7003_0_0v (fun _ => activeSpan131) n7003_0_0t6
private theorem n7003_0_0j7 : SpanFeatureComponent (atomOwner ⟨7003,by decide⟩) 131 (⟨7262909,11059200,by decide,by decide⟩ : ℚ) (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7003_0_0v (by simp) n7003_0_0t7
private theorem n7003_0_0j8 : SpanFeatureComponent (atomOwner ⟨7003,by decide⟩) 131 (⟨7262909,11059200,by decide,by decide⟩ : ℚ) (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7003_0_0v (by simp) n7003_0_0t8
private theorem n7003_0_0j9 : SpanFeatureComponent (atomOwner ⟨7003,by decide⟩) 131 (⟨7262909,11059200,by decide,by decide⟩ : ℚ) (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7003_0_0v (by simp) n7003_0_0t9
private theorem n7003_0_0j4 : SpanFeatureComponent (atomOwner ⟨7003,by decide⟩) 131 (⟨7262909,11059200,by decide,by decide⟩ : ℚ) (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7003_valid endpointValue7004_valid endpointPass7003_4
private theorem n7003_0_0j10 : SpanFeatureComponent (atomOwner ⟨7003,by decide⟩) 131 (⟨7262909,11059200,by decide,by decide⟩ : ℚ) (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7003_valid endpointValue7004_valid endpointPass7003_10
theorem atomReplay7003 : Numerics.SpanFeatureBounds (atomOwner ⟨7003,by decide⟩) (atomSpan ⟨7003,by decide⟩) (atomLeft ⟨7003,by decide⟩) (atomRight ⟨7003,by decide⟩) := by
  have hs : atomSpan ⟨7003,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7003,by decide⟩ = (⟨7262909,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7003,by decide⟩ = (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7003_0_0j0
  · exact n7003_0_0j1
  · exact n7003_0_0j2
  · exact n7003_0_0j3
  · exact n7003_0_0j4
  · exact n7003_0_0j5
  · exact n7003_0_0j6
  · exact n7003_0_0j7
  · exact n7003_0_0j8
  · exact n7003_0_0j9
  · exact n7003_0_0j10
private theorem n7004_0_0j0 : SpanFeatureComponent (atomOwner ⟨7004,by decide⟩) 131 (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) (⟨137730197,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7004_0_0v (by simp) n7004_0_0t0
private theorem n7004_0_0j1 : SpanFeatureComponent (atomOwner ⟨7004,by decide⟩) 131 (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) (⟨137730197,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7004_0_0v (by simp) n7004_0_0t1
private theorem n7004_0_0j2 : SpanFeatureComponent (atomOwner ⟨7004,by decide⟩) 131 (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) (⟨137730197,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7004_0_0v (by simp) n7004_0_0t2
private theorem n7004_0_0j3 : SpanFeatureComponent (atomOwner ⟨7004,by decide⟩) 131 (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) (⟨137730197,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7004_0_0v (by simp) n7004_0_0t3
private theorem n7004_0_0j5 : SpanFeatureComponent (atomOwner ⟨7004,by decide⟩) 131 (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) (⟨137730197,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7004_0_0v (by simp) n7004_0_0t5
private theorem n7004_0_0j6 : SpanFeatureComponent (atomOwner ⟨7004,by decide⟩) 131 (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) (⟨137730197,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7004_0_0v (fun _ => activeSpan131) n7004_0_0t6
private theorem n7004_0_0j7 : SpanFeatureComponent (atomOwner ⟨7004,by decide⟩) 131 (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) (⟨137730197,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7004_0_0v (by simp) n7004_0_0t7
private theorem n7004_0_0j8 : SpanFeatureComponent (atomOwner ⟨7004,by decide⟩) 131 (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) (⟨137730197,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7004_0_0v (by simp) n7004_0_0t8
private theorem n7004_0_0j9 : SpanFeatureComponent (atomOwner ⟨7004,by decide⟩) 131 (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) (⟨137730197,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7004_0_0v (by simp) n7004_0_0t9
private theorem n7004_0_0j4 : SpanFeatureComponent (atomOwner ⟨7004,by decide⟩) 131 (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) (⟨137730197,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7004_valid endpointValue7005_valid endpointPass7004_4
private theorem n7004_0_0j10 : SpanFeatureComponent (atomOwner ⟨7004,by decide⟩) 131 (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) (⟨137730197,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7004_valid endpointValue7005_valid endpointPass7004_10
theorem atomReplay7004 : Numerics.SpanFeatureBounds (atomOwner ⟨7004,by decide⟩) (atomSpan ⟨7004,by decide⟩) (atomLeft ⟨7004,by decide⟩) (atomRight ⟨7004,by decide⟩) := by
  have hs : atomSpan ⟨7004,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7004,by decide⟩ = (⟨29749298671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7004,by decide⟩ = (⟨137730197,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7004_0_0j0
  · exact n7004_0_0j1
  · exact n7004_0_0j2
  · exact n7004_0_0j3
  · exact n7004_0_0j4
  · exact n7004_0_0j5
  · exact n7004_0_0j6
  · exact n7004_0_0j7
  · exact n7004_0_0j8
  · exact n7004_0_0j9
  · exact n7004_0_0j10
private theorem n7005_0_0j0 : SpanFeatureComponent (atomOwner ⟨7005,by decide⟩) 131 (⟨137730197,209715200,by decide,by decide⟩ : ℚ) (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7005_0_0v (by simp) n7005_0_0t0
private theorem n7005_0_0j1 : SpanFeatureComponent (atomOwner ⟨7005,by decide⟩) 131 (⟨137730197,209715200,by decide,by decide⟩ : ℚ) (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7005_0_0v (by simp) n7005_0_0t1
private theorem n7005_0_0j2 : SpanFeatureComponent (atomOwner ⟨7005,by decide⟩) 131 (⟨137730197,209715200,by decide,by decide⟩ : ℚ) (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7005_0_0v (by simp) n7005_0_0t2
private theorem n7005_0_0j3 : SpanFeatureComponent (atomOwner ⟨7005,by decide⟩) 131 (⟨137730197,209715200,by decide,by decide⟩ : ℚ) (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7005_0_0v (by simp) n7005_0_0t3
private theorem n7005_0_0j5 : SpanFeatureComponent (atomOwner ⟨7005,by decide⟩) 131 (⟨137730197,209715200,by decide,by decide⟩ : ℚ) (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7005_0_0v (by simp) n7005_0_0t5
private theorem n7005_0_0j6 : SpanFeatureComponent (atomOwner ⟨7005,by decide⟩) 131 (⟨137730197,209715200,by decide,by decide⟩ : ℚ) (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7005_0_0v (fun _ => activeSpan131) n7005_0_0t6
private theorem n7005_0_0j7 : SpanFeatureComponent (atomOwner ⟨7005,by decide⟩) 131 (⟨137730197,209715200,by decide,by decide⟩ : ℚ) (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7005_0_0v (by simp) n7005_0_0t7
private theorem n7005_0_0j8 : SpanFeatureComponent (atomOwner ⟨7005,by decide⟩) 131 (⟨137730197,209715200,by decide,by decide⟩ : ℚ) (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7005_0_0v (by simp) n7005_0_0t8
private theorem n7005_0_0j9 : SpanFeatureComponent (atomOwner ⟨7005,by decide⟩) 131 (⟨137730197,209715200,by decide,by decide⟩ : ℚ) (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7005_0_0v (by simp) n7005_0_0t9
private theorem n7005_0_0j4 : SpanFeatureComponent (atomOwner ⟨7005,by decide⟩) 131 (⟨137730197,209715200,by decide,by decide⟩ : ℚ) (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7005_valid endpointValue7006_valid endpointPass7005_4
private theorem n7005_0_0j10 : SpanFeatureComponent (atomOwner ⟨7005,by decide⟩) 131 (⟨137730197,209715200,by decide,by decide⟩ : ℚ) (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7005_valid endpointValue7006_valid endpointPass7005_10
theorem atomReplay7005 : Numerics.SpanFeatureBounds (atomOwner ⟨7005,by decide⟩) (atomSpan ⟨7005,by decide⟩) (atomLeft ⟨7005,by decide⟩) (atomRight ⟨7005,by decide⟩) := by
  have hs : atomSpan ⟨7005,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7005,by decide⟩ = (⟨137730197,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7005,by decide⟩ = (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7005_0_0j0
  · exact n7005_0_0j1
  · exact n7005_0_0j2
  · exact n7005_0_0j3
  · exact n7005_0_0j4
  · exact n7005_0_0j5
  · exact n7005_0_0j6
  · exact n7005_0_0j7
  · exact n7005_0_0j8
  · exact n7005_0_0j9
  · exact n7005_0_0j10
private theorem n7006_0_0j0 : SpanFeatureComponent (atomOwner ⟨7006,by decide⟩) 131 (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) (⟨464852683,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7006_0_0v (by simp) n7006_0_0t0
private theorem n7006_0_0j1 : SpanFeatureComponent (atomOwner ⟨7006,by decide⟩) 131 (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) (⟨464852683,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7006_0_0v (by simp) n7006_0_0t1
private theorem n7006_0_0j2 : SpanFeatureComponent (atomOwner ⟨7006,by decide⟩) 131 (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) (⟨464852683,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7006_0_0v (by simp) n7006_0_0t2
private theorem n7006_0_0j3 : SpanFeatureComponent (atomOwner ⟨7006,by decide⟩) 131 (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) (⟨464852683,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7006_0_0v (by simp) n7006_0_0t3
private theorem n7006_0_0j5 : SpanFeatureComponent (atomOwner ⟨7006,by decide⟩) 131 (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) (⟨464852683,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7006_0_0v (by simp) n7006_0_0t5
private theorem n7006_0_0j6 : SpanFeatureComponent (atomOwner ⟨7006,by decide⟩) 131 (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) (⟨464852683,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7006_0_0v (fun _ => activeSpan131) n7006_0_0t6
private theorem n7006_0_0j7 : SpanFeatureComponent (atomOwner ⟨7006,by decide⟩) 131 (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) (⟨464852683,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7006_0_0v (by simp) n7006_0_0t7
private theorem n7006_0_0j8 : SpanFeatureComponent (atomOwner ⟨7006,by decide⟩) 131 (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) (⟨464852683,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7006_0_0v (by simp) n7006_0_0t8
private theorem n7006_0_0j9 : SpanFeatureComponent (atomOwner ⟨7006,by decide⟩) 131 (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) (⟨464852683,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7006_0_0v (by simp) n7006_0_0t9
private theorem n7006_0_0j4 : SpanFeatureComponent (atomOwner ⟨7006,by decide⟩) 131 (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) (⟨464852683,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7006_valid endpointValue7007_valid endpointPass7006_4
private theorem n7006_0_0j10 : SpanFeatureComponent (atomOwner ⟨7006,by decide⟩) 131 (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) (⟨464852683,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7006_valid endpointValue7007_valid endpointPass7006_10
theorem atomReplay7006 : Numerics.SpanFeatureBounds (atomOwner ⟨7006,by decide⟩) (atomSpan ⟨7006,by decide⟩) (atomLeft ⟨7006,by decide⟩) (atomRight ⟨7006,by decide⟩) := by
  have hs : atomSpan ⟨7006,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7006,by decide⟩ = (⟨29750146901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7006,by decide⟩ = (⟨464852683,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7006_0_0j0
  · exact n7006_0_0j1
  · exact n7006_0_0j2
  · exact n7006_0_0j3
  · exact n7006_0_0j4
  · exact n7006_0_0j5
  · exact n7006_0_0j6
  · exact n7006_0_0j7
  · exact n7006_0_0j8
  · exact n7006_0_0j9
  · exact n7006_0_0j10
private theorem n7007_0_0j0 : SpanFeatureComponent (atomOwner ⟨7007,by decide⟩) 131 (⟨464852683,707788800,by decide,by decide⟩ : ℚ) (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7007_0_0v (by simp) n7007_0_0t0
private theorem n7007_0_0j1 : SpanFeatureComponent (atomOwner ⟨7007,by decide⟩) 131 (⟨464852683,707788800,by decide,by decide⟩ : ℚ) (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7007_0_0v (by simp) n7007_0_0t1
private theorem n7007_0_0j2 : SpanFeatureComponent (atomOwner ⟨7007,by decide⟩) 131 (⟨464852683,707788800,by decide,by decide⟩ : ℚ) (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7007_0_0v (by simp) n7007_0_0t2
private theorem n7007_0_0j3 : SpanFeatureComponent (atomOwner ⟨7007,by decide⟩) 131 (⟨464852683,707788800,by decide,by decide⟩ : ℚ) (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7007_0_0v (by simp) n7007_0_0t3
private theorem n7007_0_0j5 : SpanFeatureComponent (atomOwner ⟨7007,by decide⟩) 131 (⟨464852683,707788800,by decide,by decide⟩ : ℚ) (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7007_0_0v (by simp) n7007_0_0t5
private theorem n7007_0_0j6 : SpanFeatureComponent (atomOwner ⟨7007,by decide⟩) 131 (⟨464852683,707788800,by decide,by decide⟩ : ℚ) (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7007_0_0v (fun _ => activeSpan131) n7007_0_0t6
private theorem n7007_0_0j7 : SpanFeatureComponent (atomOwner ⟨7007,by decide⟩) 131 (⟨464852683,707788800,by decide,by decide⟩ : ℚ) (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7007_0_0v (by simp) n7007_0_0t7
private theorem n7007_0_0j8 : SpanFeatureComponent (atomOwner ⟨7007,by decide⟩) 131 (⟨464852683,707788800,by decide,by decide⟩ : ℚ) (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7007_0_0v (by simp) n7007_0_0t8
private theorem n7007_0_0j9 : SpanFeatureComponent (atomOwner ⟨7007,by decide⟩) 131 (⟨464852683,707788800,by decide,by decide⟩ : ℚ) (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7007_0_0v (by simp) n7007_0_0t9
private theorem n7007_0_0j4 : SpanFeatureComponent (atomOwner ⟨7007,by decide⟩) 131 (⟨464852683,707788800,by decide,by decide⟩ : ℚ) (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7007_valid endpointValue7008_valid endpointPass7007_4
private theorem n7007_0_0j10 : SpanFeatureComponent (atomOwner ⟨7007,by decide⟩) 131 (⟨464852683,707788800,by decide,by decide⟩ : ℚ) (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7007_valid endpointValue7008_valid endpointPass7007_10
theorem atomReplay7007 : Numerics.SpanFeatureBounds (atomOwner ⟨7007,by decide⟩) (atomSpan ⟨7007,by decide⟩) (atomLeft ⟨7007,by decide⟩) (atomRight ⟨7007,by decide⟩) := by
  have hs : atomSpan ⟨7007,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7007,by decide⟩ = (⟨464852683,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7007,by decide⟩ = (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7007_0_0j0
  · exact n7007_0_0j1
  · exact n7007_0_0j2
  · exact n7007_0_0j3
  · exact n7007_0_0j4
  · exact n7007_0_0j5
  · exact n7007_0_0j6
  · exact n7007_0_0j7
  · exact n7007_0_0j8
  · exact n7007_0_0j9
  · exact n7007_0_0j10

theorem replayPart218 : CoversIndices AtomReplayed 6976 7008 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6976 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6976
  · intro h
    exact atomReplay6977
  · intro h
    exact atomReplay6978
  · intro h
    exact atomReplay6979
  · intro h
    exact atomReplay6980
  · intro h
    exact atomReplay6981
  · intro h
    exact atomReplay6982
  · intro h
    exact atomReplay6983
  · intro h
    exact atomReplay6984
  · intro h
    exact atomReplay6985
  · intro h
    exact atomReplay6986
  · intro h
    exact atomReplay6987
  · intro h
    exact atomReplay6988
  · intro h
    exact atomReplay6989
  · intro h
    exact atomReplay6990
  · intro h
    exact atomReplay6991
  · intro h
    exact atomReplay6992
  · intro h
    exact atomReplay6993
  · intro h
    exact atomReplay6994
  · intro h
    exact atomReplay6995
  · intro h
    exact atomReplay6996
  · intro h
    exact atomReplay6997
  · intro h
    exact atomReplay6998
  · intro h
    exact atomReplay6999
  · intro h
    exact atomReplay7000
  · intro h
    exact atomReplay7001
  · intro h
    exact atomReplay7002
  · intro h
    exact atomReplay7003
  · intro h
    exact atomReplay7004
  · intro h
    exact atomReplay7005
  · intro h
    exact atomReplay7006
  · intro h
    exact atomReplay7007
end Frankl.CertificateFeature
