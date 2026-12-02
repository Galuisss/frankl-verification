import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part224
import Frankl.CertificateFeatureReplay.Part222
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7168_0_0j0 : SpanFeatureComponent (atomOwner ⟨7168,by decide⟩) 131 (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7168_0_0v (by simp) n7168_0_0t0
private theorem n7168_0_0j1 : SpanFeatureComponent (atomOwner ⟨7168,by decide⟩) 131 (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7168_0_0v (by simp) n7168_0_0t1
private theorem n7168_0_0j2 : SpanFeatureComponent (atomOwner ⟨7168,by decide⟩) 131 (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7168_0_0v (by simp) n7168_0_0t2
private theorem n7168_0_0j3 : SpanFeatureComponent (atomOwner ⟨7168,by decide⟩) 131 (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7168_0_0v (by simp) n7168_0_0t3
private theorem n7168_0_0j5 : SpanFeatureComponent (atomOwner ⟨7168,by decide⟩) 131 (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7168_0_0v (by simp) n7168_0_0t5
private theorem n7168_0_0j6 : SpanFeatureComponent (atomOwner ⟨7168,by decide⟩) 131 (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7168_0_0v (fun _ => activeSpan131) n7168_0_0t6
private theorem n7168_0_0j7 : SpanFeatureComponent (atomOwner ⟨7168,by decide⟩) 131 (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7168_0_0v (by simp) n7168_0_0t7
private theorem n7168_0_0j8 : SpanFeatureComponent (atomOwner ⟨7168,by decide⟩) 131 (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7168_0_0v (by simp) n7168_0_0t8
private theorem n7168_0_0j9 : SpanFeatureComponent (atomOwner ⟨7168,by decide⟩) 131 (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7168_0_0v (by simp) n7168_0_0t9
private theorem n7168_0_0j4 : SpanFeatureComponent (atomOwner ⟨7168,by decide⟩) 131 (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7168_valid endpointValue7169_valid endpointPass7168_4
private theorem n7168_0_0j10 : SpanFeatureComponent (atomOwner ⟨7168,by decide⟩) 131 (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7168_valid endpointValue7169_valid endpointPass7168_10
theorem atomReplay7168 : Numerics.SpanFeatureBounds (atomOwner ⟨7168,by decide⟩) (atomSpan ⟨7168,by decide⟩) (atomLeft ⟨7168,by decide⟩) (atomRight ⟨7168,by decide⟩) := by
  have hs : atomSpan ⟨7168,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7168,by decide⟩ = (⟨29820739859,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7168,by decide⟩ = (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7168_0_0j0
  · exact n7168_0_0j1
  · exact n7168_0_0j2
  · exact n7168_0_0j3
  · exact n7168_0_0j4
  · exact n7168_0_0j5
  · exact n7168_0_0j6
  · exact n7168_0_0j7
  · exact n7168_0_0j8
  · exact n7168_0_0j9
  · exact n7168_0_0j10
private theorem n7169_0_0j0 : SpanFeatureComponent (atomOwner ⟨7169,by decide⟩) 131 (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7169_0_0v (by simp) n7169_0_0t0
private theorem n7169_0_0j1 : SpanFeatureComponent (atomOwner ⟨7169,by decide⟩) 131 (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7169_0_0v (by simp) n7169_0_0t1
private theorem n7169_0_0j2 : SpanFeatureComponent (atomOwner ⟨7169,by decide⟩) 131 (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7169_0_0v (by simp) n7169_0_0t2
private theorem n7169_0_0j3 : SpanFeatureComponent (atomOwner ⟨7169,by decide⟩) 131 (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7169_0_0v (by simp) n7169_0_0t3
private theorem n7169_0_0j5 : SpanFeatureComponent (atomOwner ⟨7169,by decide⟩) 131 (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7169_0_0v (by simp) n7169_0_0t5
private theorem n7169_0_0j6 : SpanFeatureComponent (atomOwner ⟨7169,by decide⟩) 131 (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7169_0_0v (fun _ => activeSpan131) n7169_0_0t6
private theorem n7169_0_0j7 : SpanFeatureComponent (atomOwner ⟨7169,by decide⟩) 131 (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7169_0_0v (by simp) n7169_0_0t7
private theorem n7169_0_0j8 : SpanFeatureComponent (atomOwner ⟨7169,by decide⟩) 131 (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7169_0_0v (by simp) n7169_0_0t8
private theorem n7169_0_0j9 : SpanFeatureComponent (atomOwner ⟨7169,by decide⟩) 131 (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7169_0_0v (by simp) n7169_0_0t9
private theorem n7169_0_0j4 : SpanFeatureComponent (atomOwner ⟨7169,by decide⟩) 131 (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7169_valid endpointValue7170_valid endpointPass7169_4
private theorem n7169_0_0j10 : SpanFeatureComponent (atomOwner ⟨7169,by decide⟩) 131 (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7169_valid endpointValue7170_valid endpointPass7169_10
theorem atomReplay7169 : Numerics.SpanFeatureBounds (atomOwner ⟨7169,by decide⟩) (atomSpan ⟨7169,by decide⟩) (atomLeft ⟨7169,by decide⟩) (atomRight ⟨7169,by decide⟩) := by
  have hs : atomSpan ⟨7169,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7169,by decide⟩ = (⟨3727645037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7169,by decide⟩ = (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7169_0_0j0
  · exact n7169_0_0j1
  · exact n7169_0_0j2
  · exact n7169_0_0j3
  · exact n7169_0_0j4
  · exact n7169_0_0j5
  · exact n7169_0_0j6
  · exact n7169_0_0j7
  · exact n7169_0_0j8
  · exact n7169_0_0j9
  · exact n7169_0_0j10
private theorem n7170_0_0j0 : SpanFeatureComponent (atomOwner ⟨7170,by decide⟩) 131 (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) (⟨58246093,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7170_0_0v (by simp) n7170_0_0t0
private theorem n7170_0_0j1 : SpanFeatureComponent (atomOwner ⟨7170,by decide⟩) 131 (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) (⟨58246093,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7170_0_0v (by simp) n7170_0_0t1
private theorem n7170_0_0j2 : SpanFeatureComponent (atomOwner ⟨7170,by decide⟩) 131 (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) (⟨58246093,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7170_0_0v (by simp) n7170_0_0t2
private theorem n7170_0_0j3 : SpanFeatureComponent (atomOwner ⟨7170,by decide⟩) 131 (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) (⟨58246093,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7170_0_0v (by simp) n7170_0_0t3
private theorem n7170_0_0j5 : SpanFeatureComponent (atomOwner ⟨7170,by decide⟩) 131 (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) (⟨58246093,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7170_0_0v (by simp) n7170_0_0t5
private theorem n7170_0_0j6 : SpanFeatureComponent (atomOwner ⟨7170,by decide⟩) 131 (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) (⟨58246093,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7170_0_0v (fun _ => activeSpan131) n7170_0_0t6
private theorem n7170_0_0j7 : SpanFeatureComponent (atomOwner ⟨7170,by decide⟩) 131 (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) (⟨58246093,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7170_0_0v (by simp) n7170_0_0t7
private theorem n7170_0_0j8 : SpanFeatureComponent (atomOwner ⟨7170,by decide⟩) 131 (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) (⟨58246093,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7170_0_0v (by simp) n7170_0_0t8
private theorem n7170_0_0j9 : SpanFeatureComponent (atomOwner ⟨7170,by decide⟩) 131 (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) (⟨58246093,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7170_0_0v (by simp) n7170_0_0t9
private theorem n7170_0_0j4 : SpanFeatureComponent (atomOwner ⟨7170,by decide⟩) 131 (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) (⟨58246093,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7170_valid endpointValue7171_valid endpointPass7170_4
private theorem n7170_0_0j10 : SpanFeatureComponent (atomOwner ⟨7170,by decide⟩) 131 (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) (⟨58246093,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7170_valid endpointValue7171_valid endpointPass7170_10
theorem atomReplay7170 : Numerics.SpanFeatureBounds (atomOwner ⟨7170,by decide⟩) (atomSpan ⟨7170,by decide⟩) (atomLeft ⟨7170,by decide⟩) (atomRight ⟨7170,by decide⟩) := by
  have hs : atomSpan ⟨7170,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7170,by decide⟩ = (⟨1104502971,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7170,by decide⟩ = (⟨58246093,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7170_0_0j0
  · exact n7170_0_0j1
  · exact n7170_0_0j2
  · exact n7170_0_0j3
  · exact n7170_0_0j4
  · exact n7170_0_0j5
  · exact n7170_0_0j6
  · exact n7170_0_0j7
  · exact n7170_0_0j8
  · exact n7170_0_0j9
  · exact n7170_0_0j10
private theorem n7171_0_0j0 : SpanFeatureComponent (atomOwner ⟨7171,by decide⟩) 131 (⟨58246093,88473600,by decide,by decide⟩ : ℚ) (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7171_0_0v (by simp) n7171_0_0t0
private theorem n7171_0_0j1 : SpanFeatureComponent (atomOwner ⟨7171,by decide⟩) 131 (⟨58246093,88473600,by decide,by decide⟩ : ℚ) (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7171_0_0v (by simp) n7171_0_0t1
private theorem n7171_0_0j2 : SpanFeatureComponent (atomOwner ⟨7171,by decide⟩) 131 (⟨58246093,88473600,by decide,by decide⟩ : ℚ) (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7171_0_0v (by simp) n7171_0_0t2
private theorem n7171_0_0j3 : SpanFeatureComponent (atomOwner ⟨7171,by decide⟩) 131 (⟨58246093,88473600,by decide,by decide⟩ : ℚ) (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7171_0_0v (by simp) n7171_0_0t3
private theorem n7171_0_0j5 : SpanFeatureComponent (atomOwner ⟨7171,by decide⟩) 131 (⟨58246093,88473600,by decide,by decide⟩ : ℚ) (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7171_0_0v (by simp) n7171_0_0t5
private theorem n7171_0_0j6 : SpanFeatureComponent (atomOwner ⟨7171,by decide⟩) 131 (⟨58246093,88473600,by decide,by decide⟩ : ℚ) (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7171_0_0v (fun _ => activeSpan131) n7171_0_0t6
private theorem n7171_0_0j7 : SpanFeatureComponent (atomOwner ⟨7171,by decide⟩) 131 (⟨58246093,88473600,by decide,by decide⟩ : ℚ) (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7171_0_0v (by simp) n7171_0_0t7
private theorem n7171_0_0j8 : SpanFeatureComponent (atomOwner ⟨7171,by decide⟩) 131 (⟨58246093,88473600,by decide,by decide⟩ : ℚ) (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7171_0_0v (by simp) n7171_0_0t8
private theorem n7171_0_0j9 : SpanFeatureComponent (atomOwner ⟨7171,by decide⟩) 131 (⟨58246093,88473600,by decide,by decide⟩ : ℚ) (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7171_0_0v (by simp) n7171_0_0t9
private theorem n7171_0_0j4 : SpanFeatureComponent (atomOwner ⟨7171,by decide⟩) 131 (⟨58246093,88473600,by decide,by decide⟩ : ℚ) (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7171_valid endpointValue7172_valid endpointPass7171_4
private theorem n7171_0_0j10 : SpanFeatureComponent (atomOwner ⟨7171,by decide⟩) 131 (⟨58246093,88473600,by decide,by decide⟩ : ℚ) (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7171_valid endpointValue7172_valid endpointPass7171_10
theorem atomReplay7171 : Numerics.SpanFeatureBounds (atomOwner ⟨7171,by decide⟩) (atomSpan ⟨7171,by decide⟩) (atomLeft ⟨7171,by decide⟩) (atomRight ⟨7171,by decide⟩) := by
  have hs : atomSpan ⟨7171,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7171,by decide⟩ = (⟨58246093,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7171,by decide⟩ = (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7171_0_0j0
  · exact n7171_0_0j1
  · exact n7171_0_0j2
  · exact n7171_0_0j3
  · exact n7171_0_0j4
  · exact n7171_0_0j5
  · exact n7171_0_0j6
  · exact n7171_0_0j7
  · exact n7171_0_0j8
  · exact n7171_0_0j9
  · exact n7171_0_0j10
private theorem n7172_0_0j0 : SpanFeatureComponent (atomOwner ⟨7172,by decide⟩) 131 (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) (⟨138068689,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7172_0_0v (by simp) n7172_0_0t0
private theorem n7172_0_0j1 : SpanFeatureComponent (atomOwner ⟨7172,by decide⟩) 131 (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) (⟨138068689,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7172_0_0v (by simp) n7172_0_0t1
private theorem n7172_0_0j2 : SpanFeatureComponent (atomOwner ⟨7172,by decide⟩) 131 (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) (⟨138068689,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7172_0_0v (by simp) n7172_0_0t2
private theorem n7172_0_0j3 : SpanFeatureComponent (atomOwner ⟨7172,by decide⟩) 131 (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) (⟨138068689,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7172_0_0v (by simp) n7172_0_0t3
private theorem n7172_0_0j5 : SpanFeatureComponent (atomOwner ⟨7172,by decide⟩) 131 (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) (⟨138068689,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7172_0_0v (by simp) n7172_0_0t5
private theorem n7172_0_0j6 : SpanFeatureComponent (atomOwner ⟨7172,by decide⟩) 131 (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) (⟨138068689,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7172_0_0v (fun _ => activeSpan131) n7172_0_0t6
private theorem n7172_0_0j7 : SpanFeatureComponent (atomOwner ⟨7172,by decide⟩) 131 (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) (⟨138068689,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7172_0_0v (by simp) n7172_0_0t7
private theorem n7172_0_0j8 : SpanFeatureComponent (atomOwner ⟨7172,by decide⟩) 131 (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) (⟨138068689,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7172_0_0v (by simp) n7172_0_0t8
private theorem n7172_0_0j9 : SpanFeatureComponent (atomOwner ⟨7172,by decide⟩) 131 (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) (⟨138068689,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7172_0_0v (by simp) n7172_0_0t9
private theorem n7172_0_0j4 : SpanFeatureComponent (atomOwner ⟨7172,by decide⟩) 131 (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) (⟨138068689,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7172_valid endpointValue7173_valid endpointPass7172_4
private theorem n7172_0_0j10 : SpanFeatureComponent (atomOwner ⟨7172,by decide⟩) 131 (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) (⟨138068689,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7172_valid endpointValue7173_valid endpointPass7172_10
theorem atomReplay7172 : Numerics.SpanFeatureBounds (atomOwner ⟨7172,by decide⟩) (atomSpan ⟨7172,by decide⟩) (atomLeft ⟨7172,by decide⟩) (atomRight ⟨7172,by decide⟩) := by
  have hs : atomSpan ⟨7172,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7172,by decide⟩ = (⟨29822418487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7172,by decide⟩ = (⟨138068689,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7172_0_0j0
  · exact n7172_0_0j1
  · exact n7172_0_0j2
  · exact n7172_0_0j3
  · exact n7172_0_0j4
  · exact n7172_0_0j5
  · exact n7172_0_0j6
  · exact n7172_0_0j7
  · exact n7172_0_0j8
  · exact n7172_0_0j9
  · exact n7172_0_0j10
private theorem n7173_0_0j0 : SpanFeatureComponent (atomOwner ⟨7173,by decide⟩) 131 (⟨138068689,209715200,by decide,by decide⟩ : ℚ) (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7173_0_0v (by simp) n7173_0_0t0
private theorem n7173_0_0j1 : SpanFeatureComponent (atomOwner ⟨7173,by decide⟩) 131 (⟨138068689,209715200,by decide,by decide⟩ : ℚ) (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7173_0_0v (by simp) n7173_0_0t1
private theorem n7173_0_0j2 : SpanFeatureComponent (atomOwner ⟨7173,by decide⟩) 131 (⟨138068689,209715200,by decide,by decide⟩ : ℚ) (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7173_0_0v (by simp) n7173_0_0t2
private theorem n7173_0_0j3 : SpanFeatureComponent (atomOwner ⟨7173,by decide⟩) 131 (⟨138068689,209715200,by decide,by decide⟩ : ℚ) (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7173_0_0v (by simp) n7173_0_0t3
private theorem n7173_0_0j5 : SpanFeatureComponent (atomOwner ⟨7173,by decide⟩) 131 (⟨138068689,209715200,by decide,by decide⟩ : ℚ) (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7173_0_0v (by simp) n7173_0_0t5
private theorem n7173_0_0j6 : SpanFeatureComponent (atomOwner ⟨7173,by decide⟩) 131 (⟨138068689,209715200,by decide,by decide⟩ : ℚ) (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7173_0_0v (fun _ => activeSpan131) n7173_0_0t6
private theorem n7173_0_0j7 : SpanFeatureComponent (atomOwner ⟨7173,by decide⟩) 131 (⟨138068689,209715200,by decide,by decide⟩ : ℚ) (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7173_0_0v (by simp) n7173_0_0t7
private theorem n7173_0_0j8 : SpanFeatureComponent (atomOwner ⟨7173,by decide⟩) 131 (⟨138068689,209715200,by decide,by decide⟩ : ℚ) (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7173_0_0v (by simp) n7173_0_0t8
private theorem n7173_0_0j9 : SpanFeatureComponent (atomOwner ⟨7173,by decide⟩) 131 (⟨138068689,209715200,by decide,by decide⟩ : ℚ) (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7173_0_0v (by simp) n7173_0_0t9
private theorem n7173_0_0j4 : SpanFeatureComponent (atomOwner ⟨7173,by decide⟩) 131 (⟨138068689,209715200,by decide,by decide⟩ : ℚ) (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7173_valid endpointValue7174_valid endpointPass7173_4
private theorem n7173_0_0j10 : SpanFeatureComponent (atomOwner ⟨7173,by decide⟩) 131 (⟨138068689,209715200,by decide,by decide⟩ : ℚ) (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7173_valid endpointValue7174_valid endpointPass7173_10
theorem atomReplay7173 : Numerics.SpanFeatureBounds (atomOwner ⟨7173,by decide⟩) (atomSpan ⟨7173,by decide⟩) (atomLeft ⟨7173,by decide⟩) (atomRight ⟨7173,by decide⟩) := by
  have hs : atomSpan ⟨7173,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7173,by decide⟩ = (⟨138068689,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7173,by decide⟩ = (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7173_0_0j0
  · exact n7173_0_0j1
  · exact n7173_0_0j2
  · exact n7173_0_0j3
  · exact n7173_0_0j4
  · exact n7173_0_0j5
  · exact n7173_0_0j6
  · exact n7173_0_0j7
  · exact n7173_0_0j8
  · exact n7173_0_0j9
  · exact n7173_0_0j10
private theorem n7174_0_0j0 : SpanFeatureComponent (atomOwner ⟨7174,by decide⟩) 131 (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) (⟨465994873,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7174_0_0v (by simp) n7174_0_0t0
private theorem n7174_0_0j1 : SpanFeatureComponent (atomOwner ⟨7174,by decide⟩) 131 (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) (⟨465994873,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7174_0_0v (by simp) n7174_0_0t1
private theorem n7174_0_0j2 : SpanFeatureComponent (atomOwner ⟨7174,by decide⟩) 131 (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) (⟨465994873,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7174_0_0v (by simp) n7174_0_0t2
private theorem n7174_0_0j3 : SpanFeatureComponent (atomOwner ⟨7174,by decide⟩) 131 (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) (⟨465994873,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7174_0_0v (by simp) n7174_0_0t3
private theorem n7174_0_0j5 : SpanFeatureComponent (atomOwner ⟨7174,by decide⟩) 131 (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) (⟨465994873,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7174_0_0v (by simp) n7174_0_0t5
private theorem n7174_0_0j6 : SpanFeatureComponent (atomOwner ⟨7174,by decide⟩) 131 (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) (⟨465994873,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7174_0_0v (fun _ => activeSpan131) n7174_0_0t6
private theorem n7174_0_0j7 : SpanFeatureComponent (atomOwner ⟨7174,by decide⟩) 131 (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) (⟨465994873,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7174_0_0v (by simp) n7174_0_0t7
private theorem n7174_0_0j8 : SpanFeatureComponent (atomOwner ⟨7174,by decide⟩) 131 (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) (⟨465994873,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7174_0_0v (by simp) n7174_0_0t8
private theorem n7174_0_0j9 : SpanFeatureComponent (atomOwner ⟨7174,by decide⟩) 131 (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) (⟨465994873,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7174_0_0v (by simp) n7174_0_0t9
private theorem n7174_0_0j4 : SpanFeatureComponent (atomOwner ⟨7174,by decide⟩) 131 (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) (⟨465994873,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7174_valid endpointValue7175_valid endpointPass7174_4
private theorem n7174_0_0j10 : SpanFeatureComponent (atomOwner ⟨7174,by decide⟩) 131 (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) (⟨465994873,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7174_valid endpointValue7175_valid endpointPass7174_10
theorem atomReplay7174 : Numerics.SpanFeatureBounds (atomOwner ⟨7174,by decide⟩) (atomSpan ⟨7174,by decide⟩) (atomLeft ⟨7174,by decide⟩) (atomRight ⟨7174,by decide⟩) := by
  have hs : atomSpan ⟨7174,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7174,by decide⟩ = (⟨29823254621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7174,by decide⟩ = (⟨465994873,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7174_0_0j0
  · exact n7174_0_0j1
  · exact n7174_0_0j2
  · exact n7174_0_0j3
  · exact n7174_0_0j4
  · exact n7174_0_0j5
  · exact n7174_0_0j6
  · exact n7174_0_0j7
  · exact n7174_0_0j8
  · exact n7174_0_0j9
  · exact n7174_0_0j10
private theorem n7175_0_0j0 : SpanFeatureComponent (atomOwner ⟨7175,by decide⟩) 131 (⟨465994873,707788800,by decide,by decide⟩ : ℚ) (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7175_0_0v (by simp) n7175_0_0t0
private theorem n7175_0_0j1 : SpanFeatureComponent (atomOwner ⟨7175,by decide⟩) 131 (⟨465994873,707788800,by decide,by decide⟩ : ℚ) (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7175_0_0v (by simp) n7175_0_0t1
private theorem n7175_0_0j2 : SpanFeatureComponent (atomOwner ⟨7175,by decide⟩) 131 (⟨465994873,707788800,by decide,by decide⟩ : ℚ) (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7175_0_0v (by simp) n7175_0_0t2
private theorem n7175_0_0j3 : SpanFeatureComponent (atomOwner ⟨7175,by decide⟩) 131 (⟨465994873,707788800,by decide,by decide⟩ : ℚ) (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7175_0_0v (by simp) n7175_0_0t3
private theorem n7175_0_0j5 : SpanFeatureComponent (atomOwner ⟨7175,by decide⟩) 131 (⟨465994873,707788800,by decide,by decide⟩ : ℚ) (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7175_0_0v (by simp) n7175_0_0t5
private theorem n7175_0_0j6 : SpanFeatureComponent (atomOwner ⟨7175,by decide⟩) 131 (⟨465994873,707788800,by decide,by decide⟩ : ℚ) (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7175_0_0v (fun _ => activeSpan131) n7175_0_0t6
private theorem n7175_0_0j7 : SpanFeatureComponent (atomOwner ⟨7175,by decide⟩) 131 (⟨465994873,707788800,by decide,by decide⟩ : ℚ) (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7175_0_0v (by simp) n7175_0_0t7
private theorem n7175_0_0j8 : SpanFeatureComponent (atomOwner ⟨7175,by decide⟩) 131 (⟨465994873,707788800,by decide,by decide⟩ : ℚ) (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7175_0_0v (by simp) n7175_0_0t8
private theorem n7175_0_0j9 : SpanFeatureComponent (atomOwner ⟨7175,by decide⟩) 131 (⟨465994873,707788800,by decide,by decide⟩ : ℚ) (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7175_0_0v (by simp) n7175_0_0t9
private theorem n7175_0_0j4 : SpanFeatureComponent (atomOwner ⟨7175,by decide⟩) 131 (⟨465994873,707788800,by decide,by decide⟩ : ℚ) (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7175_valid endpointValue7176_valid endpointPass7175_4
private theorem n7175_0_0j10 : SpanFeatureComponent (atomOwner ⟨7175,by decide⟩) 131 (⟨465994873,707788800,by decide,by decide⟩ : ℚ) (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7175_valid endpointValue7176_valid endpointPass7175_10
theorem atomReplay7175 : Numerics.SpanFeatureBounds (atomOwner ⟨7175,by decide⟩) (atomSpan ⟨7175,by decide⟩) (atomLeft ⟨7175,by decide⟩) (atomRight ⟨7175,by decide⟩) := by
  have hs : atomSpan ⟨7175,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7175,by decide⟩ = (⟨465994873,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7175,by decide⟩ = (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7175_0_0j0
  · exact n7175_0_0j1
  · exact n7175_0_0j2
  · exact n7175_0_0j3
  · exact n7175_0_0j4
  · exact n7175_0_0j5
  · exact n7175_0_0j6
  · exact n7175_0_0j7
  · exact n7175_0_0j8
  · exact n7175_0_0j9
  · exact n7175_0_0j10
private theorem n7176_0_0j0 : SpanFeatureComponent (atomOwner ⟨7176,by decide⟩) 131 (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7176_0_0v (by simp) n7176_0_0t0
private theorem n7176_0_0j1 : SpanFeatureComponent (atomOwner ⟨7176,by decide⟩) 131 (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7176_0_0v (by simp) n7176_0_0t1
private theorem n7176_0_0j2 : SpanFeatureComponent (atomOwner ⟨7176,by decide⟩) 131 (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7176_0_0v (by simp) n7176_0_0t2
private theorem n7176_0_0j3 : SpanFeatureComponent (atomOwner ⟨7176,by decide⟩) 131 (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7176_0_0v (by simp) n7176_0_0t3
private theorem n7176_0_0j5 : SpanFeatureComponent (atomOwner ⟨7176,by decide⟩) 131 (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7176_0_0v (by simp) n7176_0_0t5
private theorem n7176_0_0j6 : SpanFeatureComponent (atomOwner ⟨7176,by decide⟩) 131 (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7176_0_0v (fun _ => activeSpan131) n7176_0_0t6
private theorem n7176_0_0j7 : SpanFeatureComponent (atomOwner ⟨7176,by decide⟩) 131 (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7176_0_0v (by simp) n7176_0_0t7
private theorem n7176_0_0j8 : SpanFeatureComponent (atomOwner ⟨7176,by decide⟩) 131 (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7176_0_0v (by simp) n7176_0_0t8
private theorem n7176_0_0j9 : SpanFeatureComponent (atomOwner ⟨7176,by decide⟩) 131 (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7176_0_0v (by simp) n7176_0_0t9
private theorem n7176_0_0j4 : SpanFeatureComponent (atomOwner ⟨7176,by decide⟩) 131 (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7176_valid endpointValue7177_valid endpointPass7176_4
private theorem n7176_0_0j10 : SpanFeatureComponent (atomOwner ⟨7176,by decide⟩) 131 (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7176_valid endpointValue7177_valid endpointPass7176_10
theorem atomReplay7176 : Numerics.SpanFeatureBounds (atomOwner ⟨7176,by decide⟩) (atomSpan ⟨7176,by decide⟩) (atomLeft ⟨7176,by decide⟩) (atomRight ⟨7176,by decide⟩) := by
  have hs : atomSpan ⟨7176,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7176,by decide⟩ = (⟨1104595873,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7176,by decide⟩ = (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7176_0_0j0
  · exact n7176_0_0j1
  · exact n7176_0_0j2
  · exact n7176_0_0j3
  · exact n7176_0_0j4
  · exact n7176_0_0j5
  · exact n7176_0_0j6
  · exact n7176_0_0j7
  · exact n7176_0_0j8
  · exact n7176_0_0j9
  · exact n7176_0_0j10
private theorem n7177_0_0j0 : SpanFeatureComponent (atomOwner ⟨7177,by decide⟩) 131 (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7177_0_0v (by simp) n7177_0_0t0
private theorem n7177_0_0j1 : SpanFeatureComponent (atomOwner ⟨7177,by decide⟩) 131 (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7177_0_0v (by simp) n7177_0_0t1
private theorem n7177_0_0j2 : SpanFeatureComponent (atomOwner ⟨7177,by decide⟩) 131 (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7177_0_0v (by simp) n7177_0_0t2
private theorem n7177_0_0j3 : SpanFeatureComponent (atomOwner ⟨7177,by decide⟩) 131 (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7177_0_0v (by simp) n7177_0_0t3
private theorem n7177_0_0j5 : SpanFeatureComponent (atomOwner ⟨7177,by decide⟩) 131 (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7177_0_0v (by simp) n7177_0_0t5
private theorem n7177_0_0j6 : SpanFeatureComponent (atomOwner ⟨7177,by decide⟩) 131 (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7177_0_0v (fun _ => activeSpan131) n7177_0_0t6
private theorem n7177_0_0j7 : SpanFeatureComponent (atomOwner ⟨7177,by decide⟩) 131 (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7177_0_0v (by simp) n7177_0_0t7
private theorem n7177_0_0j8 : SpanFeatureComponent (atomOwner ⟨7177,by decide⟩) 131 (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7177_0_0v (by simp) n7177_0_0t8
private theorem n7177_0_0j9 : SpanFeatureComponent (atomOwner ⟨7177,by decide⟩) 131 (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7177_0_0v (by simp) n7177_0_0t9
private theorem n7177_0_0j4 : SpanFeatureComponent (atomOwner ⟨7177,by decide⟩) 131 (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7177_valid endpointValue7178_valid endpointPass7177_4
private theorem n7177_0_0j10 : SpanFeatureComponent (atomOwner ⟨7177,by decide⟩) 131 (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7177_valid endpointValue7178_valid endpointPass7177_10
theorem atomReplay7177 : Numerics.SpanFeatureBounds (atomOwner ⟨7177,by decide⟩) (atomSpan ⟨7177,by decide⟩) (atomLeft ⟨7177,by decide⟩) (atomRight ⟨7177,by decide⟩) := by
  have hs : atomSpan ⟨7177,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7177,by decide⟩ = (⟨3728063089,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7177,by decide⟩ = (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7177_0_0j0
  · exact n7177_0_0j1
  · exact n7177_0_0j2
  · exact n7177_0_0j3
  · exact n7177_0_0j4
  · exact n7177_0_0j5
  · exact n7177_0_0j6
  · exact n7177_0_0j7
  · exact n7177_0_0j8
  · exact n7177_0_0j9
  · exact n7177_0_0j10
private theorem n7178_0_0j0 : SpanFeatureComponent (atomOwner ⟨7178,by decide⟩) 131 (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) (⟨33711,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7178_0_0v (by simp) n7178_0_0t0
private theorem n7178_0_0j1 : SpanFeatureComponent (atomOwner ⟨7178,by decide⟩) 131 (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) (⟨33711,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7178_0_0v (by simp) n7178_0_0t1
private theorem n7178_0_0j2 : SpanFeatureComponent (atomOwner ⟨7178,by decide⟩) 131 (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) (⟨33711,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7178_0_0v (by simp) n7178_0_0t2
private theorem n7178_0_0j3 : SpanFeatureComponent (atomOwner ⟨7178,by decide⟩) 131 (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) (⟨33711,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7178_0_0v (by simp) n7178_0_0t3
private theorem n7178_0_0j5 : SpanFeatureComponent (atomOwner ⟨7178,by decide⟩) 131 (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) (⟨33711,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7178_0_0v (by simp) n7178_0_0t5
private theorem n7178_0_0j6 : SpanFeatureComponent (atomOwner ⟨7178,by decide⟩) 131 (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) (⟨33711,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7178_0_0v (fun _ => activeSpan131) n7178_0_0t6
private theorem n7178_0_0j7 : SpanFeatureComponent (atomOwner ⟨7178,by decide⟩) 131 (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) (⟨33711,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7178_0_0v (by simp) n7178_0_0t7
private theorem n7178_0_0j8 : SpanFeatureComponent (atomOwner ⟨7178,by decide⟩) 131 (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) (⟨33711,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7178_0_0v (by simp) n7178_0_0t8
private theorem n7178_0_0j9 : SpanFeatureComponent (atomOwner ⟨7178,by decide⟩) 131 (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) (⟨33711,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7178_0_0v (by simp) n7178_0_0t9
private theorem n7178_0_0j4 : SpanFeatureComponent (atomOwner ⟨7178,by decide⟩) 131 (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) (⟨33711,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7178_valid endpointValue7179_valid endpointPass7178_4
private theorem n7178_0_0j10 : SpanFeatureComponent (atomOwner ⟨7178,by decide⟩) 131 (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) (⟨33711,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7178_valid endpointValue7179_valid endpointPass7178_10
theorem atomReplay7178 : Numerics.SpanFeatureBounds (atomOwner ⟨7178,by decide⟩) (atomSpan ⟨7178,by decide⟩) (atomLeft ⟨7178,by decide⟩) (atomRight ⟨7178,by decide⟩) := by
  have hs : atomSpan ⟨7178,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7178,by decide⟩ = (⟨29824920289,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7178,by decide⟩ = (⟨33711,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7178_0_0j0
  · exact n7178_0_0j1
  · exact n7178_0_0j2
  · exact n7178_0_0j3
  · exact n7178_0_0j4
  · exact n7178_0_0j5
  · exact n7178_0_0j6
  · exact n7178_0_0j7
  · exact n7178_0_0j8
  · exact n7178_0_0j9
  · exact n7178_0_0j10
private theorem n7179_0_0j0 : SpanFeatureComponent (atomOwner ⟨7179,by decide⟩) 131 (⟨33711,51200,by decide,by decide⟩ : ℚ) (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7179_0_0v (by simp) n7179_0_0t0
private theorem n7179_0_0j1 : SpanFeatureComponent (atomOwner ⟨7179,by decide⟩) 131 (⟨33711,51200,by decide,by decide⟩ : ℚ) (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7179_0_0v (by simp) n7179_0_0t1
private theorem n7179_0_0j2 : SpanFeatureComponent (atomOwner ⟨7179,by decide⟩) 131 (⟨33711,51200,by decide,by decide⟩ : ℚ) (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7179_0_0v (by simp) n7179_0_0t2
private theorem n7179_0_0j3 : SpanFeatureComponent (atomOwner ⟨7179,by decide⟩) 131 (⟨33711,51200,by decide,by decide⟩ : ℚ) (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7179_0_0v (by simp) n7179_0_0t3
private theorem n7179_0_0j5 : SpanFeatureComponent (atomOwner ⟨7179,by decide⟩) 131 (⟨33711,51200,by decide,by decide⟩ : ℚ) (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7179_0_0v (by simp) n7179_0_0t5
private theorem n7179_0_0j6 : SpanFeatureComponent (atomOwner ⟨7179,by decide⟩) 131 (⟨33711,51200,by decide,by decide⟩ : ℚ) (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7179_0_0v (fun _ => activeSpan131) n7179_0_0t6
private theorem n7179_0_0j7 : SpanFeatureComponent (atomOwner ⟨7179,by decide⟩) 131 (⟨33711,51200,by decide,by decide⟩ : ℚ) (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7179_0_0v (by simp) n7179_0_0t7
private theorem n7179_0_0j8 : SpanFeatureComponent (atomOwner ⟨7179,by decide⟩) 131 (⟨33711,51200,by decide,by decide⟩ : ℚ) (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7179_0_0v (by simp) n7179_0_0t8
private theorem n7179_0_0j9 : SpanFeatureComponent (atomOwner ⟨7179,by decide⟩) 131 (⟨33711,51200,by decide,by decide⟩ : ℚ) (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7179_0_0v (by simp) n7179_0_0t9
private theorem n7179_0_0j4 : SpanFeatureComponent (atomOwner ⟨7179,by decide⟩) 131 (⟨33711,51200,by decide,by decide⟩ : ℚ) (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7179_valid endpointValue7180_valid endpointPass7179_4
private theorem n7179_0_0j10 : SpanFeatureComponent (atomOwner ⟨7179,by decide⟩) 131 (⟨33711,51200,by decide,by decide⟩ : ℚ) (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7179_valid endpointValue7180_valid endpointPass7179_10
theorem atomReplay7179 : Numerics.SpanFeatureBounds (atomOwner ⟨7179,by decide⟩) (atomSpan ⟨7179,by decide⟩) (atomLeft ⟨7179,by decide⟩) (atomRight ⟨7179,by decide⟩) := by
  have hs : atomSpan ⟨7179,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7179,by decide⟩ = (⟨33711,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7179,by decide⟩ = (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7179_0_0j0
  · exact n7179_0_0j1
  · exact n7179_0_0j2
  · exact n7179_0_0j3
  · exact n7179_0_0j4
  · exact n7179_0_0j5
  · exact n7179_0_0j6
  · exact n7179_0_0j7
  · exact n7179_0_0j8
  · exact n7179_0_0j9
  · exact n7179_0_0j10
private theorem n7180_0_0j0 : SpanFeatureComponent (atomOwner ⟨7180,by decide⟩) 131 (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7180_0_0v (by simp) n7180_0_0t0
private theorem n7180_0_0j1 : SpanFeatureComponent (atomOwner ⟨7180,by decide⟩) 131 (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7180_0_0v (by simp) n7180_0_0t1
private theorem n7180_0_0j2 : SpanFeatureComponent (atomOwner ⟨7180,by decide⟩) 131 (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7180_0_0v (by simp) n7180_0_0t2
private theorem n7180_0_0j3 : SpanFeatureComponent (atomOwner ⟨7180,by decide⟩) 131 (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7180_0_0v (by simp) n7180_0_0t3
private theorem n7180_0_0j5 : SpanFeatureComponent (atomOwner ⟨7180,by decide⟩) 131 (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7180_0_0v (by simp) n7180_0_0t5
private theorem n7180_0_0j6 : SpanFeatureComponent (atomOwner ⟨7180,by decide⟩) 131 (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7180_0_0v (fun _ => activeSpan131) n7180_0_0t6
private theorem n7180_0_0j7 : SpanFeatureComponent (atomOwner ⟨7180,by decide⟩) 131 (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7180_0_0v (by simp) n7180_0_0t7
private theorem n7180_0_0j8 : SpanFeatureComponent (atomOwner ⟨7180,by decide⟩) 131 (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7180_0_0v (by simp) n7180_0_0t8
private theorem n7180_0_0j9 : SpanFeatureComponent (atomOwner ⟨7180,by decide⟩) 131 (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7180_0_0v (by simp) n7180_0_0t9
private theorem n7180_0_0j4 : SpanFeatureComponent (atomOwner ⟨7180,by decide⟩) 131 (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7180_valid endpointValue7181_valid endpointPass7180_4
private theorem n7180_0_0j10 : SpanFeatureComponent (atomOwner ⟨7180,by decide⟩) 131 (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7180_valid endpointValue7181_valid endpointPass7180_10
theorem atomReplay7180 : Numerics.SpanFeatureBounds (atomOwner ⟨7180,by decide⟩) (atomSpan ⟨7180,by decide⟩) (atomLeft ⟨7180,by decide⟩) (atomRight ⟨7180,by decide⟩) := by
  have hs : atomSpan ⟨7180,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7180,by decide⟩ = (⟨29825749727,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7180,by decide⟩ = (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7180_0_0j0
  · exact n7180_0_0j1
  · exact n7180_0_0j2
  · exact n7180_0_0j3
  · exact n7180_0_0j4
  · exact n7180_0_0j5
  · exact n7180_0_0j6
  · exact n7180_0_0j7
  · exact n7180_0_0j8
  · exact n7180_0_0j9
  · exact n7180_0_0j10
private theorem n7181_0_0j0 : SpanFeatureComponent (atomOwner ⟨7181,by decide⟩) 131 (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7181_0_0v (by simp) n7181_0_0t0
private theorem n7181_0_0j1 : SpanFeatureComponent (atomOwner ⟨7181,by decide⟩) 131 (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7181_0_0v (by simp) n7181_0_0t1
private theorem n7181_0_0j2 : SpanFeatureComponent (atomOwner ⟨7181,by decide⟩) 131 (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7181_0_0v (by simp) n7181_0_0t2
private theorem n7181_0_0j3 : SpanFeatureComponent (atomOwner ⟨7181,by decide⟩) 131 (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7181_0_0v (by simp) n7181_0_0t3
private theorem n7181_0_0j5 : SpanFeatureComponent (atomOwner ⟨7181,by decide⟩) 131 (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7181_0_0v (by simp) n7181_0_0t5
private theorem n7181_0_0j6 : SpanFeatureComponent (atomOwner ⟨7181,by decide⟩) 131 (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7181_0_0v (fun _ => activeSpan131) n7181_0_0t6
private theorem n7181_0_0j7 : SpanFeatureComponent (atomOwner ⟨7181,by decide⟩) 131 (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7181_0_0v (by simp) n7181_0_0t7
private theorem n7181_0_0j8 : SpanFeatureComponent (atomOwner ⟨7181,by decide⟩) 131 (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7181_0_0v (by simp) n7181_0_0t8
private theorem n7181_0_0j9 : SpanFeatureComponent (atomOwner ⟨7181,by decide⟩) 131 (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7181_0_0v (by simp) n7181_0_0t9
private theorem n7181_0_0j4 : SpanFeatureComponent (atomOwner ⟨7181,by decide⟩) 131 (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7181_valid endpointValue7182_valid endpointPass7181_4
private theorem n7181_0_0j10 : SpanFeatureComponent (atomOwner ⟨7181,by decide⟩) 131 (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7181_valid endpointValue7182_valid endpointPass7181_10
theorem atomReplay7181 : Numerics.SpanFeatureBounds (atomOwner ⟨7181,by decide⟩) (atomSpan ⟨7181,by decide⟩) (atomLeft ⟨7181,by decide⟩) (atomRight ⟨7181,by decide⟩) := by
  have hs : atomSpan ⟨7181,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7181,by decide⟩ = (⟨3728270447,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7181,by decide⟩ = (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7181_0_0j0
  · exact n7181_0_0j1
  · exact n7181_0_0j2
  · exact n7181_0_0j3
  · exact n7181_0_0j4
  · exact n7181_0_0j5
  · exact n7181_0_0j6
  · exact n7181_0_0j7
  · exact n7181_0_0j8
  · exact n7181_0_0j9
  · exact n7181_0_0j10
private theorem n7182_0_0j0 : SpanFeatureComponent (atomOwner ⟨7182,by decide⟩) 131 (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) (⟨466046711,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7182_0_0v (by simp) n7182_0_0t0
private theorem n7182_0_0j1 : SpanFeatureComponent (atomOwner ⟨7182,by decide⟩) 131 (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) (⟨466046711,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7182_0_0v (by simp) n7182_0_0t1
private theorem n7182_0_0j2 : SpanFeatureComponent (atomOwner ⟨7182,by decide⟩) 131 (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) (⟨466046711,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7182_0_0v (by simp) n7182_0_0t2
private theorem n7182_0_0j3 : SpanFeatureComponent (atomOwner ⟨7182,by decide⟩) 131 (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) (⟨466046711,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7182_0_0v (by simp) n7182_0_0t3
private theorem n7182_0_0j5 : SpanFeatureComponent (atomOwner ⟨7182,by decide⟩) 131 (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) (⟨466046711,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7182_0_0v (by simp) n7182_0_0t5
private theorem n7182_0_0j6 : SpanFeatureComponent (atomOwner ⟨7182,by decide⟩) 131 (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) (⟨466046711,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7182_0_0v (fun _ => activeSpan131) n7182_0_0t6
private theorem n7182_0_0j7 : SpanFeatureComponent (atomOwner ⟨7182,by decide⟩) 131 (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) (⟨466046711,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7182_0_0v (by simp) n7182_0_0t7
private theorem n7182_0_0j8 : SpanFeatureComponent (atomOwner ⟨7182,by decide⟩) 131 (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) (⟨466046711,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7182_0_0v (by simp) n7182_0_0t8
private theorem n7182_0_0j9 : SpanFeatureComponent (atomOwner ⟨7182,by decide⟩) 131 (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) (⟨466046711,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7182_0_0v (by simp) n7182_0_0t9
private theorem n7182_0_0j4 : SpanFeatureComponent (atomOwner ⟨7182,by decide⟩) 131 (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) (⟨466046711,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7182_valid endpointValue7183_valid endpointPass7182_4
private theorem n7182_0_0j10 : SpanFeatureComponent (atomOwner ⟨7182,by decide⟩) 131 (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) (⟨466046711,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7182_valid endpointValue7183_valid endpointPass7182_10
theorem atomReplay7182 : Numerics.SpanFeatureBounds (atomOwner ⟨7182,by decide⟩) (atomSpan ⟨7182,by decide⟩) (atomLeft ⟨7182,by decide⟩) (atomRight ⟨7182,by decide⟩) := by
  have hs : atomSpan ⟨7182,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7182,by decide⟩ = (⟨1104688031,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7182,by decide⟩ = (⟨466046711,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7182_0_0j0
  · exact n7182_0_0j1
  · exact n7182_0_0j2
  · exact n7182_0_0j3
  · exact n7182_0_0j4
  · exact n7182_0_0j5
  · exact n7182_0_0j6
  · exact n7182_0_0j7
  · exact n7182_0_0j8
  · exact n7182_0_0j9
  · exact n7182_0_0j10
private theorem n7183_0_0j0 : SpanFeatureComponent (atomOwner ⟨7183,by decide⟩) 131 (⟨466046711,707788800,by decide,by decide⟩ : ℚ) (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7183_0_0v (by simp) n7183_0_0t0
private theorem n7183_0_0j1 : SpanFeatureComponent (atomOwner ⟨7183,by decide⟩) 131 (⟨466046711,707788800,by decide,by decide⟩ : ℚ) (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7183_0_0v (by simp) n7183_0_0t1
private theorem n7183_0_0j2 : SpanFeatureComponent (atomOwner ⟨7183,by decide⟩) 131 (⟨466046711,707788800,by decide,by decide⟩ : ℚ) (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7183_0_0v (by simp) n7183_0_0t2
private theorem n7183_0_0j3 : SpanFeatureComponent (atomOwner ⟨7183,by decide⟩) 131 (⟨466046711,707788800,by decide,by decide⟩ : ℚ) (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7183_0_0v (by simp) n7183_0_0t3
private theorem n7183_0_0j5 : SpanFeatureComponent (atomOwner ⟨7183,by decide⟩) 131 (⟨466046711,707788800,by decide,by decide⟩ : ℚ) (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7183_0_0v (by simp) n7183_0_0t5
private theorem n7183_0_0j6 : SpanFeatureComponent (atomOwner ⟨7183,by decide⟩) 131 (⟨466046711,707788800,by decide,by decide⟩ : ℚ) (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7183_0_0v (fun _ => activeSpan131) n7183_0_0t6
private theorem n7183_0_0j7 : SpanFeatureComponent (atomOwner ⟨7183,by decide⟩) 131 (⟨466046711,707788800,by decide,by decide⟩ : ℚ) (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7183_0_0v (by simp) n7183_0_0t7
private theorem n7183_0_0j8 : SpanFeatureComponent (atomOwner ⟨7183,by decide⟩) 131 (⟨466046711,707788800,by decide,by decide⟩ : ℚ) (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7183_0_0v (by simp) n7183_0_0t8
private theorem n7183_0_0j9 : SpanFeatureComponent (atomOwner ⟨7183,by decide⟩) 131 (⟨466046711,707788800,by decide,by decide⟩ : ℚ) (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7183_0_0v (by simp) n7183_0_0t9
private theorem n7183_0_0j4 : SpanFeatureComponent (atomOwner ⟨7183,by decide⟩) 131 (⟨466046711,707788800,by decide,by decide⟩ : ℚ) (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7183_valid endpointValue7184_valid endpointPass7183_4
private theorem n7183_0_0j10 : SpanFeatureComponent (atomOwner ⟨7183,by decide⟩) 131 (⟨466046711,707788800,by decide,by decide⟩ : ℚ) (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7183_valid endpointValue7184_valid endpointPass7183_10
theorem atomReplay7183 : Numerics.SpanFeatureBounds (atomOwner ⟨7183,by decide⟩) (atomSpan ⟨7183,by decide⟩) (atomLeft ⟨7183,by decide⟩) (atomRight ⟨7183,by decide⟩) := by
  have hs : atomSpan ⟨7183,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7183,by decide⟩ = (⟨466046711,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7183,by decide⟩ = (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7183_0_0j0
  · exact n7183_0_0j1
  · exact n7183_0_0j2
  · exact n7183_0_0j3
  · exact n7183_0_0j4
  · exact n7183_0_0j5
  · exact n7183_0_0j6
  · exact n7183_0_0j7
  · exact n7183_0_0j8
  · exact n7183_0_0j9
  · exact n7183_0_0j10
private theorem n7184_0_0j0 : SpanFeatureComponent (atomOwner ⟨7184,by decide⟩) 131 (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) (⟨138091727,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7184_0_0v (by simp) n7184_0_0t0
private theorem n7184_0_0j1 : SpanFeatureComponent (atomOwner ⟨7184,by decide⟩) 131 (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) (⟨138091727,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7184_0_0v (by simp) n7184_0_0t1
private theorem n7184_0_0j2 : SpanFeatureComponent (atomOwner ⟨7184,by decide⟩) 131 (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) (⟨138091727,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7184_0_0v (by simp) n7184_0_0t2
private theorem n7184_0_0j3 : SpanFeatureComponent (atomOwner ⟨7184,by decide⟩) 131 (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) (⟨138091727,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7184_0_0v (by simp) n7184_0_0t3
private theorem n7184_0_0j5 : SpanFeatureComponent (atomOwner ⟨7184,by decide⟩) 131 (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) (⟨138091727,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7184_0_0v (by simp) n7184_0_0t5
private theorem n7184_0_0j6 : SpanFeatureComponent (atomOwner ⟨7184,by decide⟩) 131 (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) (⟨138091727,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7184_0_0v (fun _ => activeSpan131) n7184_0_0t6
private theorem n7184_0_0j7 : SpanFeatureComponent (atomOwner ⟨7184,by decide⟩) 131 (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) (⟨138091727,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7184_0_0v (by simp) n7184_0_0t7
private theorem n7184_0_0j8 : SpanFeatureComponent (atomOwner ⟨7184,by decide⟩) 131 (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) (⟨138091727,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7184_0_0v (by simp) n7184_0_0t8
private theorem n7184_0_0j9 : SpanFeatureComponent (atomOwner ⟨7184,by decide⟩) 131 (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) (⟨138091727,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7184_0_0v (by simp) n7184_0_0t9
private theorem n7184_0_0j4 : SpanFeatureComponent (atomOwner ⟨7184,by decide⟩) 131 (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) (⟨138091727,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7184_valid endpointValue7185_valid endpointPass7184_4
private theorem n7184_0_0j10 : SpanFeatureComponent (atomOwner ⟨7184,by decide⟩) 131 (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) (⟨138091727,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7184_valid endpointValue7185_valid endpointPass7184_10
theorem atomReplay7184 : Numerics.SpanFeatureBounds (atomOwner ⟨7184,by decide⟩) (atomSpan ⟨7184,by decide⟩) (atomLeft ⟨7184,by decide⟩) (atomRight ⟨7184,by decide⟩) := by
  have hs : atomSpan ⟨7184,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7184,by decide⟩ = (⟨29827401571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7184,by decide⟩ = (⟨138091727,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7184_0_0j0
  · exact n7184_0_0j1
  · exact n7184_0_0j2
  · exact n7184_0_0j3
  · exact n7184_0_0j4
  · exact n7184_0_0j5
  · exact n7184_0_0j6
  · exact n7184_0_0j7
  · exact n7184_0_0j8
  · exact n7184_0_0j9
  · exact n7184_0_0j10
private theorem n7185_0_0j0 : SpanFeatureComponent (atomOwner ⟨7185,by decide⟩) 131 (⟨138091727,209715200,by decide,by decide⟩ : ℚ) (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7185_0_0v (by simp) n7185_0_0t0
private theorem n7185_0_0j1 : SpanFeatureComponent (atomOwner ⟨7185,by decide⟩) 131 (⟨138091727,209715200,by decide,by decide⟩ : ℚ) (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7185_0_0v (by simp) n7185_0_0t1
private theorem n7185_0_0j2 : SpanFeatureComponent (atomOwner ⟨7185,by decide⟩) 131 (⟨138091727,209715200,by decide,by decide⟩ : ℚ) (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7185_0_0v (by simp) n7185_0_0t2
private theorem n7185_0_0j3 : SpanFeatureComponent (atomOwner ⟨7185,by decide⟩) 131 (⟨138091727,209715200,by decide,by decide⟩ : ℚ) (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7185_0_0v (by simp) n7185_0_0t3
private theorem n7185_0_0j5 : SpanFeatureComponent (atomOwner ⟨7185,by decide⟩) 131 (⟨138091727,209715200,by decide,by decide⟩ : ℚ) (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7185_0_0v (by simp) n7185_0_0t5
private theorem n7185_0_0j6 : SpanFeatureComponent (atomOwner ⟨7185,by decide⟩) 131 (⟨138091727,209715200,by decide,by decide⟩ : ℚ) (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7185_0_0v (fun _ => activeSpan131) n7185_0_0t6
private theorem n7185_0_0j7 : SpanFeatureComponent (atomOwner ⟨7185,by decide⟩) 131 (⟨138091727,209715200,by decide,by decide⟩ : ℚ) (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7185_0_0v (by simp) n7185_0_0t7
private theorem n7185_0_0j8 : SpanFeatureComponent (atomOwner ⟨7185,by decide⟩) 131 (⟨138091727,209715200,by decide,by decide⟩ : ℚ) (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7185_0_0v (by simp) n7185_0_0t8
private theorem n7185_0_0j9 : SpanFeatureComponent (atomOwner ⟨7185,by decide⟩) 131 (⟨138091727,209715200,by decide,by decide⟩ : ℚ) (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7185_0_0v (by simp) n7185_0_0t9
private theorem n7185_0_0j4 : SpanFeatureComponent (atomOwner ⟨7185,by decide⟩) 131 (⟨138091727,209715200,by decide,by decide⟩ : ℚ) (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7185_valid endpointValue7186_valid endpointPass7185_4
private theorem n7185_0_0j10 : SpanFeatureComponent (atomOwner ⟨7185,by decide⟩) 131 (⟨138091727,209715200,by decide,by decide⟩ : ℚ) (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7185_valid endpointValue7186_valid endpointPass7185_10
theorem atomReplay7185 : Numerics.SpanFeatureBounds (atomOwner ⟨7185,by decide⟩) (atomSpan ⟨7185,by decide⟩) (atomLeft ⟨7185,by decide⟩) (atomRight ⟨7185,by decide⟩) := by
  have hs : atomSpan ⟨7185,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7185,by decide⟩ = (⟨138091727,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7185,by decide⟩ = (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7185_0_0j0
  · exact n7185_0_0j1
  · exact n7185_0_0j2
  · exact n7185_0_0j3
  · exact n7185_0_0j4
  · exact n7185_0_0j5
  · exact n7185_0_0j6
  · exact n7185_0_0j7
  · exact n7185_0_0j8
  · exact n7185_0_0j9
  · exact n7185_0_0j10
private theorem n7186_0_0j0 : SpanFeatureComponent (atomOwner ⟨7186,by decide⟩) 131 (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) (⟨58259051,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7186_0_0v (by simp) n7186_0_0t0
private theorem n7186_0_0j1 : SpanFeatureComponent (atomOwner ⟨7186,by decide⟩) 131 (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) (⟨58259051,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7186_0_0v (by simp) n7186_0_0t1
private theorem n7186_0_0j2 : SpanFeatureComponent (atomOwner ⟨7186,by decide⟩) 131 (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) (⟨58259051,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7186_0_0v (by simp) n7186_0_0t2
private theorem n7186_0_0j3 : SpanFeatureComponent (atomOwner ⟨7186,by decide⟩) 131 (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) (⟨58259051,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7186_0_0v (by simp) n7186_0_0t3
private theorem n7186_0_0j5 : SpanFeatureComponent (atomOwner ⟨7186,by decide⟩) 131 (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) (⟨58259051,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7186_0_0v (by simp) n7186_0_0t5
private theorem n7186_0_0j6 : SpanFeatureComponent (atomOwner ⟨7186,by decide⟩) 131 (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) (⟨58259051,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7186_0_0v (fun _ => activeSpan131) n7186_0_0t6
private theorem n7186_0_0j7 : SpanFeatureComponent (atomOwner ⟨7186,by decide⟩) 131 (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) (⟨58259051,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7186_0_0v (by simp) n7186_0_0t7
private theorem n7186_0_0j8 : SpanFeatureComponent (atomOwner ⟨7186,by decide⟩) 131 (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) (⟨58259051,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7186_0_0v (by simp) n7186_0_0t8
private theorem n7186_0_0j9 : SpanFeatureComponent (atomOwner ⟨7186,by decide⟩) 131 (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) (⟨58259051,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7186_0_0v (by simp) n7186_0_0t9
private theorem n7186_0_0j4 : SpanFeatureComponent (atomOwner ⟨7186,by decide⟩) 131 (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) (⟨58259051,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7186_valid endpointValue7187_valid endpointPass7186_4
private theorem n7186_0_0j10 : SpanFeatureComponent (atomOwner ⟨7186,by decide⟩) 131 (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) (⟨58259051,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7186_valid endpointValue7187_valid endpointPass7186_10
theorem atomReplay7186 : Numerics.SpanFeatureBounds (atomOwner ⟨7186,by decide⟩) (atomSpan ⟨7186,by decide⟩) (atomLeft ⟨7186,by decide⟩) (atomRight ⟨7186,by decide⟩) := by
  have hs : atomSpan ⟨7186,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7186,by decide⟩ = (⟨29828223881,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7186,by decide⟩ = (⟨58259051,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7186_0_0j0
  · exact n7186_0_0j1
  · exact n7186_0_0j2
  · exact n7186_0_0j3
  · exact n7186_0_0j4
  · exact n7186_0_0j5
  · exact n7186_0_0j6
  · exact n7186_0_0j7
  · exact n7186_0_0j8
  · exact n7186_0_0j9
  · exact n7186_0_0j10
private theorem n7187_0_0j0 : SpanFeatureComponent (atomOwner ⟨7187,by decide⟩) 131 (⟨58259051,88473600,by decide,by decide⟩ : ℚ) (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7187_0_0v (by simp) n7187_0_0t0
private theorem n7187_0_0j1 : SpanFeatureComponent (atomOwner ⟨7187,by decide⟩) 131 (⟨58259051,88473600,by decide,by decide⟩ : ℚ) (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7187_0_0v (by simp) n7187_0_0t1
private theorem n7187_0_0j2 : SpanFeatureComponent (atomOwner ⟨7187,by decide⟩) 131 (⟨58259051,88473600,by decide,by decide⟩ : ℚ) (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7187_0_0v (by simp) n7187_0_0t2
private theorem n7187_0_0j3 : SpanFeatureComponent (atomOwner ⟨7187,by decide⟩) 131 (⟨58259051,88473600,by decide,by decide⟩ : ℚ) (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7187_0_0v (by simp) n7187_0_0t3
private theorem n7187_0_0j5 : SpanFeatureComponent (atomOwner ⟨7187,by decide⟩) 131 (⟨58259051,88473600,by decide,by decide⟩ : ℚ) (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7187_0_0v (by simp) n7187_0_0t5
private theorem n7187_0_0j6 : SpanFeatureComponent (atomOwner ⟨7187,by decide⟩) 131 (⟨58259051,88473600,by decide,by decide⟩ : ℚ) (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7187_0_0v (fun _ => activeSpan131) n7187_0_0t6
private theorem n7187_0_0j7 : SpanFeatureComponent (atomOwner ⟨7187,by decide⟩) 131 (⟨58259051,88473600,by decide,by decide⟩ : ℚ) (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7187_0_0v (by simp) n7187_0_0t7
private theorem n7187_0_0j8 : SpanFeatureComponent (atomOwner ⟨7187,by decide⟩) 131 (⟨58259051,88473600,by decide,by decide⟩ : ℚ) (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7187_0_0v (by simp) n7187_0_0t8
private theorem n7187_0_0j9 : SpanFeatureComponent (atomOwner ⟨7187,by decide⟩) 131 (⟨58259051,88473600,by decide,by decide⟩ : ℚ) (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7187_0_0v (by simp) n7187_0_0t9
private theorem n7187_0_0j4 : SpanFeatureComponent (atomOwner ⟨7187,by decide⟩) 131 (⟨58259051,88473600,by decide,by decide⟩ : ℚ) (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7187_valid endpointValue7188_valid endpointPass7187_4
private theorem n7187_0_0j10 : SpanFeatureComponent (atomOwner ⟨7187,by decide⟩) 131 (⟨58259051,88473600,by decide,by decide⟩ : ℚ) (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7187_valid endpointValue7188_valid endpointPass7187_10
theorem atomReplay7187 : Numerics.SpanFeatureBounds (atomOwner ⟨7187,by decide⟩) (atomSpan ⟨7187,by decide⟩) (atomLeft ⟨7187,by decide⟩) (atomRight ⟨7187,by decide⟩) := by
  have hs : atomSpan ⟨7187,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7187,by decide⟩ = (⟨58259051,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7187,by decide⟩ = (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7187_0_0j0
  · exact n7187_0_0j1
  · exact n7187_0_0j2
  · exact n7187_0_0j3
  · exact n7187_0_0j4
  · exact n7187_0_0j5
  · exact n7187_0_0j6
  · exact n7187_0_0j7
  · exact n7187_0_0j8
  · exact n7187_0_0j9
  · exact n7187_0_0j10
private theorem n7188_0_0j0 : SpanFeatureComponent (atomOwner ⟨7188,by decide⟩) 131 (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7188_0_0v (by simp) n7188_0_0t0
private theorem n7188_0_0j1 : SpanFeatureComponent (atomOwner ⟨7188,by decide⟩) 131 (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7188_0_0v (by simp) n7188_0_0t1
private theorem n7188_0_0j2 : SpanFeatureComponent (atomOwner ⟨7188,by decide⟩) 131 (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7188_0_0v (by simp) n7188_0_0t2
private theorem n7188_0_0j3 : SpanFeatureComponent (atomOwner ⟨7188,by decide⟩) 131 (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7188_0_0v (by simp) n7188_0_0t3
private theorem n7188_0_0j5 : SpanFeatureComponent (atomOwner ⟨7188,by decide⟩) 131 (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7188_0_0v (by simp) n7188_0_0t5
private theorem n7188_0_0j6 : SpanFeatureComponent (atomOwner ⟨7188,by decide⟩) 131 (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7188_0_0v (fun _ => activeSpan131) n7188_0_0t6
private theorem n7188_0_0j7 : SpanFeatureComponent (atomOwner ⟨7188,by decide⟩) 131 (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7188_0_0v (by simp) n7188_0_0t7
private theorem n7188_0_0j8 : SpanFeatureComponent (atomOwner ⟨7188,by decide⟩) 131 (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7188_0_0v (by simp) n7188_0_0t8
private theorem n7188_0_0j9 : SpanFeatureComponent (atomOwner ⟨7188,by decide⟩) 131 (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7188_0_0v (by simp) n7188_0_0t9
private theorem n7188_0_0j4 : SpanFeatureComponent (atomOwner ⟨7188,by decide⟩) 131 (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7188_valid endpointValue7189_valid endpointPass7188_4
private theorem n7188_0_0j10 : SpanFeatureComponent (atomOwner ⟨7188,by decide⟩) 131 (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7188_valid endpointValue7189_valid endpointPass7188_10
theorem atomReplay7188 : Numerics.SpanFeatureBounds (atomOwner ⟨7188,by decide⟩) (atomSpan ⟨7188,by decide⟩) (atomLeft ⟨7188,by decide⟩) (atomRight ⟨7188,by decide⟩) := by
  have hs : atomSpan ⟨7188,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7188,by decide⟩ = (⟨1104779397,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7188,by decide⟩ = (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7188_0_0j0
  · exact n7188_0_0j1
  · exact n7188_0_0j2
  · exact n7188_0_0j3
  · exact n7188_0_0j4
  · exact n7188_0_0j5
  · exact n7188_0_0j6
  · exact n7188_0_0j7
  · exact n7188_0_0j8
  · exact n7188_0_0j9
  · exact n7188_0_0j10
private theorem n7189_0_0j0 : SpanFeatureComponent (atomOwner ⟨7189,by decide⟩) 131 (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7189_0_0v (by simp) n7189_0_0t0
private theorem n7189_0_0j1 : SpanFeatureComponent (atomOwner ⟨7189,by decide⟩) 131 (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7189_0_0v (by simp) n7189_0_0t1
private theorem n7189_0_0j2 : SpanFeatureComponent (atomOwner ⟨7189,by decide⟩) 131 (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7189_0_0v (by simp) n7189_0_0t2
private theorem n7189_0_0j3 : SpanFeatureComponent (atomOwner ⟨7189,by decide⟩) 131 (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7189_0_0v (by simp) n7189_0_0t3
private theorem n7189_0_0j5 : SpanFeatureComponent (atomOwner ⟨7189,by decide⟩) 131 (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7189_0_0v (by simp) n7189_0_0t5
private theorem n7189_0_0j6 : SpanFeatureComponent (atomOwner ⟨7189,by decide⟩) 131 (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7189_0_0v (fun _ => activeSpan131) n7189_0_0t6
private theorem n7189_0_0j7 : SpanFeatureComponent (atomOwner ⟨7189,by decide⟩) 131 (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7189_0_0v (by simp) n7189_0_0t7
private theorem n7189_0_0j8 : SpanFeatureComponent (atomOwner ⟨7189,by decide⟩) 131 (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7189_0_0v (by simp) n7189_0_0t8
private theorem n7189_0_0j9 : SpanFeatureComponent (atomOwner ⟨7189,by decide⟩) 131 (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7189_0_0v (by simp) n7189_0_0t9
private theorem n7189_0_0j4 : SpanFeatureComponent (atomOwner ⟨7189,by decide⟩) 131 (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7189_valid endpointValue7190_valid endpointPass7189_4
private theorem n7189_0_0j10 : SpanFeatureComponent (atomOwner ⟨7189,by decide⟩) 131 (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7189_valid endpointValue7190_valid endpointPass7189_10
theorem atomReplay7189 : Numerics.SpanFeatureBounds (atomOwner ⟨7189,by decide⟩) (atomSpan ⟨7189,by decide⟩) (atomLeft ⟨7189,by decide⟩) (atomRight ⟨7189,by decide⟩) := by
  have hs : atomSpan ⟨7189,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7189,by decide⟩ = (⟨3728681587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7189,by decide⟩ = (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7189_0_0j0
  · exact n7189_0_0j1
  · exact n7189_0_0j2
  · exact n7189_0_0j3
  · exact n7189_0_0j4
  · exact n7189_0_0j5
  · exact n7189_0_0j6
  · exact n7189_0_0j7
  · exact n7189_0_0j8
  · exact n7189_0_0j9
  · exact n7189_0_0j10
private theorem n7190_0_0j0 : SpanFeatureComponent (atomOwner ⟨7190,by decide⟩) 131 (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) (⟨17262887,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7190_0_0v (by simp) n7190_0_0t0
private theorem n7190_0_0j1 : SpanFeatureComponent (atomOwner ⟨7190,by decide⟩) 131 (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) (⟨17262887,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7190_0_0v (by simp) n7190_0_0t1
private theorem n7190_0_0j2 : SpanFeatureComponent (atomOwner ⟨7190,by decide⟩) 131 (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) (⟨17262887,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7190_0_0v (by simp) n7190_0_0t2
private theorem n7190_0_0j3 : SpanFeatureComponent (atomOwner ⟨7190,by decide⟩) 131 (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) (⟨17262887,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7190_0_0v (by simp) n7190_0_0t3
private theorem n7190_0_0j5 : SpanFeatureComponent (atomOwner ⟨7190,by decide⟩) 131 (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) (⟨17262887,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7190_0_0v (by simp) n7190_0_0t5
private theorem n7190_0_0j6 : SpanFeatureComponent (atomOwner ⟨7190,by decide⟩) 131 (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) (⟨17262887,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7190_0_0v (fun _ => activeSpan131) n7190_0_0t6
private theorem n7190_0_0j7 : SpanFeatureComponent (atomOwner ⟨7190,by decide⟩) 131 (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) (⟨17262887,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7190_0_0v (by simp) n7190_0_0t7
private theorem n7190_0_0j8 : SpanFeatureComponent (atomOwner ⟨7190,by decide⟩) 131 (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) (⟨17262887,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7190_0_0v (by simp) n7190_0_0t8
private theorem n7190_0_0j9 : SpanFeatureComponent (atomOwner ⟨7190,by decide⟩) 131 (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) (⟨17262887,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7190_0_0v (by simp) n7190_0_0t9
private theorem n7190_0_0j4 : SpanFeatureComponent (atomOwner ⟨7190,by decide⟩) 131 (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) (⟨17262887,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7190_valid endpointValue7191_valid endpointPass7190_4
private theorem n7190_0_0j10 : SpanFeatureComponent (atomOwner ⟨7190,by decide⟩) 131 (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) (⟨17262887,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7190_valid endpointValue7191_valid endpointPass7190_10
theorem atomReplay7190 : Numerics.SpanFeatureBounds (atomOwner ⟨7190,by decide⟩) (atomSpan ⟨7190,by decide⟩) (atomLeft ⟨7190,by decide⟩) (atomRight ⟨7190,by decide⟩) := by
  have hs : atomSpan ⟨7190,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7190,by decide⟩ = (⟨29829861037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7190,by decide⟩ = (⟨17262887,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7190_0_0j0
  · exact n7190_0_0j1
  · exact n7190_0_0j2
  · exact n7190_0_0j3
  · exact n7190_0_0j4
  · exact n7190_0_0j5
  · exact n7190_0_0j6
  · exact n7190_0_0j7
  · exact n7190_0_0j8
  · exact n7190_0_0j9
  · exact n7190_0_0j10
private theorem n7191_0_0j0 : SpanFeatureComponent (atomOwner ⟨7191,by decide⟩) 131 (⟨17262887,26214400,by decide,by decide⟩ : ℚ) (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7191_0_0v (by simp) n7191_0_0t0
private theorem n7191_0_0j1 : SpanFeatureComponent (atomOwner ⟨7191,by decide⟩) 131 (⟨17262887,26214400,by decide,by decide⟩ : ℚ) (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7191_0_0v (by simp) n7191_0_0t1
private theorem n7191_0_0j2 : SpanFeatureComponent (atomOwner ⟨7191,by decide⟩) 131 (⟨17262887,26214400,by decide,by decide⟩ : ℚ) (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7191_0_0v (by simp) n7191_0_0t2
private theorem n7191_0_0j3 : SpanFeatureComponent (atomOwner ⟨7191,by decide⟩) 131 (⟨17262887,26214400,by decide,by decide⟩ : ℚ) (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7191_0_0v (by simp) n7191_0_0t3
private theorem n7191_0_0j5 : SpanFeatureComponent (atomOwner ⟨7191,by decide⟩) 131 (⟨17262887,26214400,by decide,by decide⟩ : ℚ) (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7191_0_0v (by simp) n7191_0_0t5
private theorem n7191_0_0j6 : SpanFeatureComponent (atomOwner ⟨7191,by decide⟩) 131 (⟨17262887,26214400,by decide,by decide⟩ : ℚ) (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7191_0_0v (fun _ => activeSpan131) n7191_0_0t6
private theorem n7191_0_0j7 : SpanFeatureComponent (atomOwner ⟨7191,by decide⟩) 131 (⟨17262887,26214400,by decide,by decide⟩ : ℚ) (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7191_0_0v (by simp) n7191_0_0t7
private theorem n7191_0_0j8 : SpanFeatureComponent (atomOwner ⟨7191,by decide⟩) 131 (⟨17262887,26214400,by decide,by decide⟩ : ℚ) (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7191_0_0v (by simp) n7191_0_0t8
private theorem n7191_0_0j9 : SpanFeatureComponent (atomOwner ⟨7191,by decide⟩) 131 (⟨17262887,26214400,by decide,by decide⟩ : ℚ) (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7191_0_0v (by simp) n7191_0_0t9
private theorem n7191_0_0j4 : SpanFeatureComponent (atomOwner ⟨7191,by decide⟩) 131 (⟨17262887,26214400,by decide,by decide⟩ : ℚ) (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7191_valid endpointValue7192_valid endpointPass7191_4
private theorem n7191_0_0j10 : SpanFeatureComponent (atomOwner ⟨7191,by decide⟩) 131 (⟨17262887,26214400,by decide,by decide⟩ : ℚ) (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7191_valid endpointValue7192_valid endpointPass7191_10
theorem atomReplay7191 : Numerics.SpanFeatureBounds (atomOwner ⟨7191,by decide⟩) (atomSpan ⟨7191,by decide⟩) (atomLeft ⟨7191,by decide⟩) (atomRight ⟨7191,by decide⟩) := by
  have hs : atomSpan ⟨7191,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7191,by decide⟩ = (⟨17262887,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7191,by decide⟩ = (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7191_0_0j0
  · exact n7191_0_0j1
  · exact n7191_0_0j2
  · exact n7191_0_0j3
  · exact n7191_0_0j4
  · exact n7191_0_0j5
  · exact n7191_0_0j6
  · exact n7191_0_0j7
  · exact n7191_0_0j8
  · exact n7191_0_0j9
  · exact n7191_0_0j10
private theorem n7192_0_0j0 : SpanFeatureComponent (atomOwner ⟨7192,by decide⟩) 131 (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7192_0_0v (by simp) n7192_0_0t0
private theorem n7192_0_0j1 : SpanFeatureComponent (atomOwner ⟨7192,by decide⟩) 131 (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7192_0_0v (by simp) n7192_0_0t1
private theorem n7192_0_0j2 : SpanFeatureComponent (atomOwner ⟨7192,by decide⟩) 131 (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7192_0_0v (by simp) n7192_0_0t2
private theorem n7192_0_0j3 : SpanFeatureComponent (atomOwner ⟨7192,by decide⟩) 131 (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7192_0_0v (by simp) n7192_0_0t3
private theorem n7192_0_0j5 : SpanFeatureComponent (atomOwner ⟨7192,by decide⟩) 131 (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7192_0_0v (by simp) n7192_0_0t5
private theorem n7192_0_0j6 : SpanFeatureComponent (atomOwner ⟨7192,by decide⟩) 131 (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7192_0_0v (fun _ => activeSpan131) n7192_0_0t6
private theorem n7192_0_0j7 : SpanFeatureComponent (atomOwner ⟨7192,by decide⟩) 131 (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7192_0_0v (by simp) n7192_0_0t7
private theorem n7192_0_0j8 : SpanFeatureComponent (atomOwner ⟨7192,by decide⟩) 131 (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7192_0_0v (by simp) n7192_0_0t8
private theorem n7192_0_0j9 : SpanFeatureComponent (atomOwner ⟨7192,by decide⟩) 131 (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7192_0_0v (by simp) n7192_0_0t9
private theorem n7192_0_0j4 : SpanFeatureComponent (atomOwner ⟨7192,by decide⟩) 131 (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7192_valid endpointValue7193_valid endpointPass7192_4
private theorem n7192_0_0j10 : SpanFeatureComponent (atomOwner ⟨7192,by decide⟩) 131 (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7192_valid endpointValue7193_valid endpointPass7192_10
theorem atomReplay7192 : Numerics.SpanFeatureBounds (atomOwner ⟨7192,by decide⟩) (atomSpan ⟨7192,by decide⟩) (atomLeft ⟨7192,by decide⟩) (atomRight ⟨7192,by decide⟩) := by
  have hs : atomSpan ⟨7192,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7192,by decide⟩ = (⟨29830675787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7192,by decide⟩ = (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7192_0_0j0
  · exact n7192_0_0j1
  · exact n7192_0_0j2
  · exact n7192_0_0j3
  · exact n7192_0_0j4
  · exact n7192_0_0j5
  · exact n7192_0_0j6
  · exact n7192_0_0j7
  · exact n7192_0_0j8
  · exact n7192_0_0j9
  · exact n7192_0_0j10
private theorem n7193_0_0j0 : SpanFeatureComponent (atomOwner ⟨7193,by decide⟩) 131 (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7193_0_0v (by simp) n7193_0_0t0
private theorem n7193_0_0j1 : SpanFeatureComponent (atomOwner ⟨7193,by decide⟩) 131 (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7193_0_0v (by simp) n7193_0_0t1
private theorem n7193_0_0j2 : SpanFeatureComponent (atomOwner ⟨7193,by decide⟩) 131 (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7193_0_0v (by simp) n7193_0_0t2
private theorem n7193_0_0j3 : SpanFeatureComponent (atomOwner ⟨7193,by decide⟩) 131 (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7193_0_0v (by simp) n7193_0_0t3
private theorem n7193_0_0j5 : SpanFeatureComponent (atomOwner ⟨7193,by decide⟩) 131 (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7193_0_0v (by simp) n7193_0_0t5
private theorem n7193_0_0j6 : SpanFeatureComponent (atomOwner ⟨7193,by decide⟩) 131 (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7193_0_0v (fun _ => activeSpan131) n7193_0_0t6
private theorem n7193_0_0j7 : SpanFeatureComponent (atomOwner ⟨7193,by decide⟩) 131 (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7193_0_0v (by simp) n7193_0_0t7
private theorem n7193_0_0j8 : SpanFeatureComponent (atomOwner ⟨7193,by decide⟩) 131 (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7193_0_0v (by simp) n7193_0_0t8
private theorem n7193_0_0j9 : SpanFeatureComponent (atomOwner ⟨7193,by decide⟩) 131 (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7193_0_0v (by simp) n7193_0_0t9
private theorem n7193_0_0j4 : SpanFeatureComponent (atomOwner ⟨7193,by decide⟩) 131 (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7193_valid endpointValue7194_valid endpointPass7193_4
private theorem n7193_0_0j10 : SpanFeatureComponent (atomOwner ⟨7193,by decide⟩) 131 (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7193_valid endpointValue7194_valid endpointPass7193_10
theorem atomReplay7193 : Numerics.SpanFeatureBounds (atomOwner ⟨7193,by decide⟩) (atomSpan ⟨7193,by decide⟩) (atomLeft ⟨7193,by decide⟩) (atomRight ⟨7193,by decide⟩) := by
  have hs : atomSpan ⟨7193,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7193,by decide⟩ = (⟨3728885273,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7193,by decide⟩ = (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7193_0_0j0
  · exact n7193_0_0j1
  · exact n7193_0_0j2
  · exact n7193_0_0j3
  · exact n7193_0_0j4
  · exact n7193_0_0j5
  · exact n7193_0_0j6
  · exact n7193_0_0j7
  · exact n7193_0_0j8
  · exact n7193_0_0j9
  · exact n7193_0_0j10
private theorem n7194_0_0j0 : SpanFeatureComponent (atomOwner ⟨7194,by decide⟩) 131 (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) (⟨7283177,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7194_0_0v (by simp) n7194_0_0t0
private theorem n7194_0_0j1 : SpanFeatureComponent (atomOwner ⟨7194,by decide⟩) 131 (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) (⟨7283177,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7194_0_0v (by simp) n7194_0_0t1
private theorem n7194_0_0j2 : SpanFeatureComponent (atomOwner ⟨7194,by decide⟩) 131 (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) (⟨7283177,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7194_0_0v (by simp) n7194_0_0t2
private theorem n7194_0_0j3 : SpanFeatureComponent (atomOwner ⟨7194,by decide⟩) 131 (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) (⟨7283177,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7194_0_0v (by simp) n7194_0_0t3
private theorem n7194_0_0j5 : SpanFeatureComponent (atomOwner ⟨7194,by decide⟩) 131 (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) (⟨7283177,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7194_0_0v (by simp) n7194_0_0t5
private theorem n7194_0_0j6 : SpanFeatureComponent (atomOwner ⟨7194,by decide⟩) 131 (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) (⟨7283177,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7194_0_0v (fun _ => activeSpan131) n7194_0_0t6
private theorem n7194_0_0j7 : SpanFeatureComponent (atomOwner ⟨7194,by decide⟩) 131 (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) (⟨7283177,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7194_0_0v (by simp) n7194_0_0t7
private theorem n7194_0_0j8 : SpanFeatureComponent (atomOwner ⟨7194,by decide⟩) 131 (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) (⟨7283177,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7194_0_0v (by simp) n7194_0_0t8
private theorem n7194_0_0j9 : SpanFeatureComponent (atomOwner ⟨7194,by decide⟩) 131 (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) (⟨7283177,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7194_0_0v (by simp) n7194_0_0t9
private theorem n7194_0_0j4 : SpanFeatureComponent (atomOwner ⟨7194,by decide⟩) 131 (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) (⟨7283177,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7194_valid endpointValue7195_valid endpointPass7194_4
private theorem n7194_0_0j10 : SpanFeatureComponent (atomOwner ⟨7194,by decide⟩) 131 (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) (⟨7283177,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7194_valid endpointValue7195_valid endpointPass7194_10
theorem atomReplay7194 : Numerics.SpanFeatureBounds (atomOwner ⟨7194,by decide⟩) (atomSpan ⟨7194,by decide⟩) (atomLeft ⟨7194,by decide⟩) (atomRight ⟨7194,by decide⟩) := by
  have hs : atomSpan ⟨7194,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7194,by decide⟩ = (⟨1104869923,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7194,by decide⟩ = (⟨7283177,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7194_0_0j0
  · exact n7194_0_0j1
  · exact n7194_0_0j2
  · exact n7194_0_0j3
  · exact n7194_0_0j4
  · exact n7194_0_0j5
  · exact n7194_0_0j6
  · exact n7194_0_0j7
  · exact n7194_0_0j8
  · exact n7194_0_0j9
  · exact n7194_0_0j10
private theorem n7195_0_0j0 : SpanFeatureComponent (atomOwner ⟨7195,by decide⟩) 131 (⟨7283177,11059200,by decide,by decide⟩ : ℚ) (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7195_0_0v (by simp) n7195_0_0t0
private theorem n7195_0_0j1 : SpanFeatureComponent (atomOwner ⟨7195,by decide⟩) 131 (⟨7283177,11059200,by decide,by decide⟩ : ℚ) (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7195_0_0v (by simp) n7195_0_0t1
private theorem n7195_0_0j2 : SpanFeatureComponent (atomOwner ⟨7195,by decide⟩) 131 (⟨7283177,11059200,by decide,by decide⟩ : ℚ) (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7195_0_0v (by simp) n7195_0_0t2
private theorem n7195_0_0j3 : SpanFeatureComponent (atomOwner ⟨7195,by decide⟩) 131 (⟨7283177,11059200,by decide,by decide⟩ : ℚ) (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7195_0_0v (by simp) n7195_0_0t3
private theorem n7195_0_0j5 : SpanFeatureComponent (atomOwner ⟨7195,by decide⟩) 131 (⟨7283177,11059200,by decide,by decide⟩ : ℚ) (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7195_0_0v (by simp) n7195_0_0t5
private theorem n7195_0_0j6 : SpanFeatureComponent (atomOwner ⟨7195,by decide⟩) 131 (⟨7283177,11059200,by decide,by decide⟩ : ℚ) (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7195_0_0v (fun _ => activeSpan131) n7195_0_0t6
private theorem n7195_0_0j7 : SpanFeatureComponent (atomOwner ⟨7195,by decide⟩) 131 (⟨7283177,11059200,by decide,by decide⟩ : ℚ) (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7195_0_0v (by simp) n7195_0_0t7
private theorem n7195_0_0j8 : SpanFeatureComponent (atomOwner ⟨7195,by decide⟩) 131 (⟨7283177,11059200,by decide,by decide⟩ : ℚ) (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7195_0_0v (by simp) n7195_0_0t8
private theorem n7195_0_0j9 : SpanFeatureComponent (atomOwner ⟨7195,by decide⟩) 131 (⟨7283177,11059200,by decide,by decide⟩ : ℚ) (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7195_0_0v (by simp) n7195_0_0t9
private theorem n7195_0_0j4 : SpanFeatureComponent (atomOwner ⟨7195,by decide⟩) 131 (⟨7283177,11059200,by decide,by decide⟩ : ℚ) (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7195_valid endpointValue7196_valid endpointPass7195_4
private theorem n7195_0_0j10 : SpanFeatureComponent (atomOwner ⟨7195,by decide⟩) 131 (⟨7283177,11059200,by decide,by decide⟩ : ℚ) (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7195_valid endpointValue7196_valid endpointPass7195_10
theorem atomReplay7195 : Numerics.SpanFeatureBounds (atomOwner ⟨7195,by decide⟩) (atomSpan ⟨7195,by decide⟩) (atomLeft ⟨7195,by decide⟩) (atomRight ⟨7195,by decide⟩) := by
  have hs : atomSpan ⟨7195,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7195,by decide⟩ = (⟨7283177,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7195,by decide⟩ = (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7195_0_0j0
  · exact n7195_0_0j1
  · exact n7195_0_0j2
  · exact n7195_0_0j3
  · exact n7195_0_0j4
  · exact n7195_0_0j5
  · exact n7195_0_0j6
  · exact n7195_0_0j7
  · exact n7195_0_0j8
  · exact n7195_0_0j9
  · exact n7195_0_0j10
private theorem n7196_0_0j0 : SpanFeatureComponent (atomOwner ⟨7196,by decide⟩) 131 (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) (⟨138114357,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7196_0_0v (by simp) n7196_0_0t0
private theorem n7196_0_0j1 : SpanFeatureComponent (atomOwner ⟨7196,by decide⟩) 131 (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) (⟨138114357,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7196_0_0v (by simp) n7196_0_0t1
private theorem n7196_0_0j2 : SpanFeatureComponent (atomOwner ⟨7196,by decide⟩) 131 (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) (⟨138114357,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7196_0_0v (by simp) n7196_0_0t2
private theorem n7196_0_0j3 : SpanFeatureComponent (atomOwner ⟨7196,by decide⟩) 131 (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) (⟨138114357,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7196_0_0v (by simp) n7196_0_0t3
private theorem n7196_0_0j5 : SpanFeatureComponent (atomOwner ⟨7196,by decide⟩) 131 (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) (⟨138114357,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7196_0_0v (by simp) n7196_0_0t5
private theorem n7196_0_0j6 : SpanFeatureComponent (atomOwner ⟨7196,by decide⟩) 131 (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) (⟨138114357,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7196_0_0v (fun _ => activeSpan131) n7196_0_0t6
private theorem n7196_0_0j7 : SpanFeatureComponent (atomOwner ⟨7196,by decide⟩) 131 (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) (⟨138114357,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7196_0_0v (by simp) n7196_0_0t7
private theorem n7196_0_0j8 : SpanFeatureComponent (atomOwner ⟨7196,by decide⟩) 131 (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) (⟨138114357,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7196_0_0v (by simp) n7196_0_0t8
private theorem n7196_0_0j9 : SpanFeatureComponent (atomOwner ⟨7196,by decide⟩) 131 (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) (⟨138114357,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7196_0_0v (by simp) n7196_0_0t9
private theorem n7196_0_0j4 : SpanFeatureComponent (atomOwner ⟨7196,by decide⟩) 131 (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) (⟨138114357,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7196_valid endpointValue7197_valid endpointPass7196_4
private theorem n7196_0_0j10 : SpanFeatureComponent (atomOwner ⟨7196,by decide⟩) 131 (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) (⟨138114357,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7196_valid endpointValue7197_valid endpointPass7196_10
theorem atomReplay7196 : Numerics.SpanFeatureBounds (atomOwner ⟨7196,by decide⟩) (atomSpan ⟨7196,by decide⟩) (atomLeft ⟨7196,by decide⟩) (atomRight ⟨7196,by decide⟩) := by
  have hs : atomSpan ⟨7196,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7196,by decide⟩ = (⟨29832297391,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7196,by decide⟩ = (⟨138114357,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7196_0_0j0
  · exact n7196_0_0j1
  · exact n7196_0_0j2
  · exact n7196_0_0j3
  · exact n7196_0_0j4
  · exact n7196_0_0j5
  · exact n7196_0_0j6
  · exact n7196_0_0j7
  · exact n7196_0_0j8
  · exact n7196_0_0j9
  · exact n7196_0_0j10
private theorem n7197_0_0j0 : SpanFeatureComponent (atomOwner ⟨7197,by decide⟩) 131 (⟨138114357,209715200,by decide,by decide⟩ : ℚ) (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7197_0_0v (by simp) n7197_0_0t0
private theorem n7197_0_0j1 : SpanFeatureComponent (atomOwner ⟨7197,by decide⟩) 131 (⟨138114357,209715200,by decide,by decide⟩ : ℚ) (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7197_0_0v (by simp) n7197_0_0t1
private theorem n7197_0_0j2 : SpanFeatureComponent (atomOwner ⟨7197,by decide⟩) 131 (⟨138114357,209715200,by decide,by decide⟩ : ℚ) (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7197_0_0v (by simp) n7197_0_0t2
private theorem n7197_0_0j3 : SpanFeatureComponent (atomOwner ⟨7197,by decide⟩) 131 (⟨138114357,209715200,by decide,by decide⟩ : ℚ) (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7197_0_0v (by simp) n7197_0_0t3
private theorem n7197_0_0j5 : SpanFeatureComponent (atomOwner ⟨7197,by decide⟩) 131 (⟨138114357,209715200,by decide,by decide⟩ : ℚ) (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7197_0_0v (by simp) n7197_0_0t5
private theorem n7197_0_0j6 : SpanFeatureComponent (atomOwner ⟨7197,by decide⟩) 131 (⟨138114357,209715200,by decide,by decide⟩ : ℚ) (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7197_0_0v (fun _ => activeSpan131) n7197_0_0t6
private theorem n7197_0_0j7 : SpanFeatureComponent (atomOwner ⟨7197,by decide⟩) 131 (⟨138114357,209715200,by decide,by decide⟩ : ℚ) (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7197_0_0v (by simp) n7197_0_0t7
private theorem n7197_0_0j8 : SpanFeatureComponent (atomOwner ⟨7197,by decide⟩) 131 (⟨138114357,209715200,by decide,by decide⟩ : ℚ) (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7197_0_0v (by simp) n7197_0_0t8
private theorem n7197_0_0j9 : SpanFeatureComponent (atomOwner ⟨7197,by decide⟩) 131 (⟨138114357,209715200,by decide,by decide⟩ : ℚ) (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7197_0_0v (by simp) n7197_0_0t9
private theorem n7197_0_0j4 : SpanFeatureComponent (atomOwner ⟨7197,by decide⟩) 131 (⟨138114357,209715200,by decide,by decide⟩ : ℚ) (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7197_valid endpointValue7198_valid endpointPass7197_4
private theorem n7197_0_0j10 : SpanFeatureComponent (atomOwner ⟨7197,by decide⟩) 131 (⟨138114357,209715200,by decide,by decide⟩ : ℚ) (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7197_valid endpointValue7198_valid endpointPass7197_10
theorem atomReplay7197 : Numerics.SpanFeatureBounds (atomOwner ⟨7197,by decide⟩) (atomSpan ⟨7197,by decide⟩) (atomLeft ⟨7197,by decide⟩) (atomRight ⟨7197,by decide⟩) := by
  have hs : atomSpan ⟨7197,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7197,by decide⟩ = (⟨138114357,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7197,by decide⟩ = (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7197_0_0j0
  · exact n7197_0_0j1
  · exact n7197_0_0j2
  · exact n7197_0_0j3
  · exact n7197_0_0j4
  · exact n7197_0_0j5
  · exact n7197_0_0j6
  · exact n7197_0_0j7
  · exact n7197_0_0j8
  · exact n7197_0_0j9
  · exact n7197_0_0j10
private theorem n7198_0_0j0 : SpanFeatureComponent (atomOwner ⟨7198,by decide⟩) 131 (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) (⟨466148539,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7198_0_0v (by simp) n7198_0_0t0
private theorem n7198_0_0j1 : SpanFeatureComponent (atomOwner ⟨7198,by decide⟩) 131 (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) (⟨466148539,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7198_0_0v (by simp) n7198_0_0t1
private theorem n7198_0_0j2 : SpanFeatureComponent (atomOwner ⟨7198,by decide⟩) 131 (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) (⟨466148539,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7198_0_0v (by simp) n7198_0_0t2
private theorem n7198_0_0j3 : SpanFeatureComponent (atomOwner ⟨7198,by decide⟩) 131 (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) (⟨466148539,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7198_0_0v (by simp) n7198_0_0t3
private theorem n7198_0_0j5 : SpanFeatureComponent (atomOwner ⟨7198,by decide⟩) 131 (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) (⟨466148539,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7198_0_0v (by simp) n7198_0_0t5
private theorem n7198_0_0j6 : SpanFeatureComponent (atomOwner ⟨7198,by decide⟩) 131 (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) (⟨466148539,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7198_0_0v (fun _ => activeSpan131) n7198_0_0t6
private theorem n7198_0_0j7 : SpanFeatureComponent (atomOwner ⟨7198,by decide⟩) 131 (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) (⟨466148539,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7198_0_0v (by simp) n7198_0_0t7
private theorem n7198_0_0j8 : SpanFeatureComponent (atomOwner ⟨7198,by decide⟩) 131 (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) (⟨466148539,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7198_0_0v (by simp) n7198_0_0t8
private theorem n7198_0_0j9 : SpanFeatureComponent (atomOwner ⟨7198,by decide⟩) 131 (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) (⟨466148539,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7198_0_0v (by simp) n7198_0_0t9
private theorem n7198_0_0j4 : SpanFeatureComponent (atomOwner ⟨7198,by decide⟩) 131 (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) (⟨466148539,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7198_valid endpointValue7199_valid endpointPass7198_4
private theorem n7198_0_0j10 : SpanFeatureComponent (atomOwner ⟨7198,by decide⟩) 131 (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) (⟨466148539,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7198_valid endpointValue7199_valid endpointPass7198_10
theorem atomReplay7198 : Numerics.SpanFeatureBounds (atomOwner ⟨7198,by decide⟩) (atomSpan ⟨7198,by decide⟩) (atomLeft ⟨7198,by decide⟩) (atomRight ⟨7198,by decide⟩) := by
  have hs : atomSpan ⟨7198,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7198,by decide⟩ = (⟨29833104149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7198,by decide⟩ = (⟨466148539,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7198_0_0j0
  · exact n7198_0_0j1
  · exact n7198_0_0j2
  · exact n7198_0_0j3
  · exact n7198_0_0j4
  · exact n7198_0_0j5
  · exact n7198_0_0j6
  · exact n7198_0_0j7
  · exact n7198_0_0j8
  · exact n7198_0_0j9
  · exact n7198_0_0j10
private theorem n7199_0_0j0 : SpanFeatureComponent (atomOwner ⟨7199,by decide⟩) 131 (⟨466148539,707788800,by decide,by decide⟩ : ℚ) (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7199_0_0v (by simp) n7199_0_0t0
private theorem n7199_0_0j1 : SpanFeatureComponent (atomOwner ⟨7199,by decide⟩) 131 (⟨466148539,707788800,by decide,by decide⟩ : ℚ) (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7199_0_0v (by simp) n7199_0_0t1
private theorem n7199_0_0j2 : SpanFeatureComponent (atomOwner ⟨7199,by decide⟩) 131 (⟨466148539,707788800,by decide,by decide⟩ : ℚ) (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7199_0_0v (by simp) n7199_0_0t2
private theorem n7199_0_0j3 : SpanFeatureComponent (atomOwner ⟨7199,by decide⟩) 131 (⟨466148539,707788800,by decide,by decide⟩ : ℚ) (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7199_0_0v (by simp) n7199_0_0t3
private theorem n7199_0_0j5 : SpanFeatureComponent (atomOwner ⟨7199,by decide⟩) 131 (⟨466148539,707788800,by decide,by decide⟩ : ℚ) (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7199_0_0v (by simp) n7199_0_0t5
private theorem n7199_0_0j6 : SpanFeatureComponent (atomOwner ⟨7199,by decide⟩) 131 (⟨466148539,707788800,by decide,by decide⟩ : ℚ) (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7199_0_0v (fun _ => activeSpan131) n7199_0_0t6
private theorem n7199_0_0j7 : SpanFeatureComponent (atomOwner ⟨7199,by decide⟩) 131 (⟨466148539,707788800,by decide,by decide⟩ : ℚ) (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7199_0_0v (by simp) n7199_0_0t7
private theorem n7199_0_0j8 : SpanFeatureComponent (atomOwner ⟨7199,by decide⟩) 131 (⟨466148539,707788800,by decide,by decide⟩ : ℚ) (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7199_0_0v (by simp) n7199_0_0t8
private theorem n7199_0_0j9 : SpanFeatureComponent (atomOwner ⟨7199,by decide⟩) 131 (⟨466148539,707788800,by decide,by decide⟩ : ℚ) (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7199_0_0v (by simp) n7199_0_0t9
private theorem n7199_0_0j4 : SpanFeatureComponent (atomOwner ⟨7199,by decide⟩) 131 (⟨466148539,707788800,by decide,by decide⟩ : ℚ) (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7199_valid endpointValue7200_valid endpointPass7199_4
private theorem n7199_0_0j10 : SpanFeatureComponent (atomOwner ⟨7199,by decide⟩) 131 (⟨466148539,707788800,by decide,by decide⟩ : ℚ) (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7199_valid endpointValue7200_valid endpointPass7199_10
theorem atomReplay7199 : Numerics.SpanFeatureBounds (atomOwner ⟨7199,by decide⟩) (atomSpan ⟨7199,by decide⟩) (atomLeft ⟨7199,by decide⟩) (atomRight ⟨7199,by decide⟩) := by
  have hs : atomSpan ⟨7199,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7199,by decide⟩ = (⟨466148539,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7199,by decide⟩ = (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7199_0_0j0
  · exact n7199_0_0j1
  · exact n7199_0_0j2
  · exact n7199_0_0j3
  · exact n7199_0_0j4
  · exact n7199_0_0j5
  · exact n7199_0_0j6
  · exact n7199_0_0j7
  · exact n7199_0_0j8
  · exact n7199_0_0j9
  · exact n7199_0_0j10

theorem replayPart224 : CoversIndices AtomReplayed 7168 7200 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7168 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7168
  · intro h
    exact atomReplay7169
  · intro h
    exact atomReplay7170
  · intro h
    exact atomReplay7171
  · intro h
    exact atomReplay7172
  · intro h
    exact atomReplay7173
  · intro h
    exact atomReplay7174
  · intro h
    exact atomReplay7175
  · intro h
    exact atomReplay7176
  · intro h
    exact atomReplay7177
  · intro h
    exact atomReplay7178
  · intro h
    exact atomReplay7179
  · intro h
    exact atomReplay7180
  · intro h
    exact atomReplay7181
  · intro h
    exact atomReplay7182
  · intro h
    exact atomReplay7183
  · intro h
    exact atomReplay7184
  · intro h
    exact atomReplay7185
  · intro h
    exact atomReplay7186
  · intro h
    exact atomReplay7187
  · intro h
    exact atomReplay7188
  · intro h
    exact atomReplay7189
  · intro h
    exact atomReplay7190
  · intro h
    exact atomReplay7191
  · intro h
    exact atomReplay7192
  · intro h
    exact atomReplay7193
  · intro h
    exact atomReplay7194
  · intro h
    exact atomReplay7195
  · intro h
    exact atomReplay7196
  · intro h
    exact atomReplay7197
  · intro h
    exact atomReplay7198
  · intro h
    exact atomReplay7199
end Frankl.CertificateFeature
