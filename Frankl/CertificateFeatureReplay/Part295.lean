import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part295
import Frankl.CertificateFeatureReplay.Part293
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9440_0_0j0 : SpanFeatureComponent (atomOwner ⟨9440,by decide⟩) 135 (⟨11997781,17694720,by decide,by decide⟩ : ℚ) (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9440_0_0v (by simp) n9440_0_0t0
private theorem n9440_0_0j1 : SpanFeatureComponent (atomOwner ⟨9440,by decide⟩) 135 (⟨11997781,17694720,by decide,by decide⟩ : ℚ) (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9440_0_0v (by simp) n9440_0_0t1
private theorem n9440_0_0j2 : SpanFeatureComponent (atomOwner ⟨9440,by decide⟩) 135 (⟨11997781,17694720,by decide,by decide⟩ : ℚ) (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9440_0_0v (by simp) n9440_0_0t2
private theorem n9440_0_0j3 : SpanFeatureComponent (atomOwner ⟨9440,by decide⟩) 135 (⟨11997781,17694720,by decide,by decide⟩ : ℚ) (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9440_0_0v (by simp) n9440_0_0t3
private theorem n9440_0_0j5 : SpanFeatureComponent (atomOwner ⟨9440,by decide⟩) 135 (⟨11997781,17694720,by decide,by decide⟩ : ℚ) (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9440_0_0v (by simp) n9440_0_0t5
private theorem n9440_0_0j6 : SpanFeatureComponent (atomOwner ⟨9440,by decide⟩) 135 (⟨11997781,17694720,by decide,by decide⟩ : ℚ) (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9440_0_0v (fun _ => activeSpan135) n9440_0_0t6
private theorem n9440_0_0j7 : SpanFeatureComponent (atomOwner ⟨9440,by decide⟩) 135 (⟨11997781,17694720,by decide,by decide⟩ : ℚ) (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9440_0_0v (by simp) n9440_0_0t7
private theorem n9440_0_0j8 : SpanFeatureComponent (atomOwner ⟨9440,by decide⟩) 135 (⟨11997781,17694720,by decide,by decide⟩ : ℚ) (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9440_0_0v (by simp) n9440_0_0t8
private theorem n9440_0_0j9 : SpanFeatureComponent (atomOwner ⟨9440,by decide⟩) 135 (⟨11997781,17694720,by decide,by decide⟩ : ℚ) (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9440_0_0v (by simp) n9440_0_0t9
private theorem n9440_0_0j4 : SpanFeatureComponent (atomOwner ⟨9440,by decide⟩) 135 (⟨11997781,17694720,by decide,by decide⟩ : ℚ) (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9440_valid endpointValue9441_valid endpointPass9440_4
private theorem n9440_0_0j10 : SpanFeatureComponent (atomOwner ⟨9440,by decide⟩) 135 (⟨11997781,17694720,by decide,by decide⟩ : ℚ) (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9440_valid endpointValue9441_valid endpointPass9440_10
theorem atomReplay9440 : Numerics.SpanFeatureBounds (atomOwner ⟨9440,by decide⟩) (atomSpan ⟨9440,by decide⟩) (atomLeft ⟨9440,by decide⟩) (atomRight ⟨9440,by decide⟩) := by
  have hs : atomSpan ⟨9440,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9440,by decide⟩ = (⟨11997781,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9440,by decide⟩ = (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9440_0_0j0
  · exact n9440_0_0j1
  · exact n9440_0_0j2
  · exact n9440_0_0j3
  · exact n9440_0_0j4
  · exact n9440_0_0j5
  · exact n9440_0_0j6
  · exact n9440_0_0j7
  · exact n9440_0_0j8
  · exact n9440_0_0j9
  · exact n9440_0_0j10
private theorem n9441_0_0j0 : SpanFeatureComponent (atomOwner ⟨9441,by decide⟩) 135 (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) (⟨153575923,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9441_0_0v (by simp) n9441_0_0t0
private theorem n9441_0_0j1 : SpanFeatureComponent (atomOwner ⟨9441,by decide⟩) 135 (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) (⟨153575923,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9441_0_0v (by simp) n9441_0_0t1
private theorem n9441_0_0j2 : SpanFeatureComponent (atomOwner ⟨9441,by decide⟩) 135 (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) (⟨153575923,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9441_0_0v (by simp) n9441_0_0t2
private theorem n9441_0_0j3 : SpanFeatureComponent (atomOwner ⟨9441,by decide⟩) 135 (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) (⟨153575923,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9441_0_0v (by simp) n9441_0_0t3
private theorem n9441_0_0j5 : SpanFeatureComponent (atomOwner ⟨9441,by decide⟩) 135 (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) (⟨153575923,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9441_0_0v (by simp) n9441_0_0t5
private theorem n9441_0_0j6 : SpanFeatureComponent (atomOwner ⟨9441,by decide⟩) 135 (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) (⟨153575923,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9441_0_0v (fun _ => activeSpan135) n9441_0_0t6
private theorem n9441_0_0j7 : SpanFeatureComponent (atomOwner ⟨9441,by decide⟩) 135 (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) (⟨153575923,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9441_0_0v (by simp) n9441_0_0t7
private theorem n9441_0_0j8 : SpanFeatureComponent (atomOwner ⟨9441,by decide⟩) 135 (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) (⟨153575923,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9441_0_0v (by simp) n9441_0_0t8
private theorem n9441_0_0j9 : SpanFeatureComponent (atomOwner ⟨9441,by decide⟩) 135 (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) (⟨153575923,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9441_0_0v (by simp) n9441_0_0t9
private theorem n9441_0_0j4 : SpanFeatureComponent (atomOwner ⟨9441,by decide⟩) 135 (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) (⟨153575923,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9441_valid endpointValue9442_valid endpointPass9441_4
private theorem n9441_0_0j10 : SpanFeatureComponent (atomOwner ⟨9441,by decide⟩) 135 (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) (⟨153575923,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9441_valid endpointValue9442_valid endpointPass9441_10
theorem atomReplay9441 : Numerics.SpanFeatureBounds (atomOwner ⟨9441,by decide⟩) (atomSpan ⟨9441,by decide⟩) (atomLeft ⟨9441,by decide⟩) (atomRight ⟨9441,by decide⟩) := by
  have hs : atomSpan ⟨9441,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9441,by decide⟩ = (⟨1137583413,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9441,by decide⟩ = (⟨153575923,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9441_0_0j0
  · exact n9441_0_0j1
  · exact n9441_0_0j2
  · exact n9441_0_0j3
  · exact n9441_0_0j4
  · exact n9441_0_0j5
  · exact n9441_0_0j6
  · exact n9441_0_0j7
  · exact n9441_0_0j8
  · exact n9441_0_0j9
  · exact n9441_0_0j10
private theorem n9442_0_0j0 : SpanFeatureComponent (atomOwner ⟨9442,by decide⟩) 135 (⟨153575923,226492416,by decide,by decide⟩ : ℚ) (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9442_0_0v (by simp) n9442_0_0t0
private theorem n9442_0_0j1 : SpanFeatureComponent (atomOwner ⟨9442,by decide⟩) 135 (⟨153575923,226492416,by decide,by decide⟩ : ℚ) (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9442_0_0v (by simp) n9442_0_0t1
private theorem n9442_0_0j2 : SpanFeatureComponent (atomOwner ⟨9442,by decide⟩) 135 (⟨153575923,226492416,by decide,by decide⟩ : ℚ) (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9442_0_0v (by simp) n9442_0_0t2
private theorem n9442_0_0j3 : SpanFeatureComponent (atomOwner ⟨9442,by decide⟩) 135 (⟨153575923,226492416,by decide,by decide⟩ : ℚ) (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9442_0_0v (by simp) n9442_0_0t3
private theorem n9442_0_0j5 : SpanFeatureComponent (atomOwner ⟨9442,by decide⟩) 135 (⟨153575923,226492416,by decide,by decide⟩ : ℚ) (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9442_0_0v (by simp) n9442_0_0t5
private theorem n9442_0_0j6 : SpanFeatureComponent (atomOwner ⟨9442,by decide⟩) 135 (⟨153575923,226492416,by decide,by decide⟩ : ℚ) (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9442_0_0v (fun _ => activeSpan135) n9442_0_0t6
private theorem n9442_0_0j7 : SpanFeatureComponent (atomOwner ⟨9442,by decide⟩) 135 (⟨153575923,226492416,by decide,by decide⟩ : ℚ) (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9442_0_0v (by simp) n9442_0_0t7
private theorem n9442_0_0j8 : SpanFeatureComponent (atomOwner ⟨9442,by decide⟩) 135 (⟨153575923,226492416,by decide,by decide⟩ : ℚ) (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9442_0_0v (by simp) n9442_0_0t8
private theorem n9442_0_0j9 : SpanFeatureComponent (atomOwner ⟨9442,by decide⟩) 135 (⟨153575923,226492416,by decide,by decide⟩ : ℚ) (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9442_0_0v (by simp) n9442_0_0t9
private theorem n9442_0_0j4 : SpanFeatureComponent (atomOwner ⟨9442,by decide⟩) 135 (⟨153575923,226492416,by decide,by decide⟩ : ℚ) (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9442_valid endpointValue9443_valid endpointPass9442_4
private theorem n9442_0_0j10 : SpanFeatureComponent (atomOwner ⟨9442,by decide⟩) 135 (⟨153575923,226492416,by decide,by decide⟩ : ℚ) (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9442_valid endpointValue9443_valid endpointPass9442_10
theorem atomReplay9442 : Numerics.SpanFeatureBounds (atomOwner ⟨9442,by decide⟩) (atomSpan ⟨9442,by decide⟩) (atomLeft ⟨9442,by decide⟩) (atomRight ⟨9442,by decide⟩) := by
  have hs : atomSpan ⟨9442,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9442,by decide⟩ = (⟨153575923,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9442,by decide⟩ = (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9442_0_0j0
  · exact n9442_0_0j1
  · exact n9442_0_0j2
  · exact n9442_0_0j3
  · exact n9442_0_0j4
  · exact n9442_0_0j5
  · exact n9442_0_0j6
  · exact n9442_0_0j7
  · exact n9442_0_0j8
  · exact n9442_0_0j9
  · exact n9442_0_0j10
private theorem n9443_0_0j0 : SpanFeatureComponent (atomOwner ⟨9443,by decide⟩) 135 (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) (⟨17775491,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9443_0_0v (by simp) n9443_0_0t0
private theorem n9443_0_0j1 : SpanFeatureComponent (atomOwner ⟨9443,by decide⟩) 135 (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) (⟨17775491,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9443_0_0v (by simp) n9443_0_0t1
private theorem n9443_0_0j2 : SpanFeatureComponent (atomOwner ⟨9443,by decide⟩) 135 (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) (⟨17775491,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9443_0_0v (by simp) n9443_0_0t2
private theorem n9443_0_0j3 : SpanFeatureComponent (atomOwner ⟨9443,by decide⟩) 135 (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) (⟨17775491,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9443_0_0v (by simp) n9443_0_0t3
private theorem n9443_0_0j5 : SpanFeatureComponent (atomOwner ⟨9443,by decide⟩) 135 (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) (⟨17775491,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9443_0_0v (by simp) n9443_0_0t5
private theorem n9443_0_0j6 : SpanFeatureComponent (atomOwner ⟨9443,by decide⟩) 135 (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) (⟨17775491,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9443_0_0v (fun _ => activeSpan135) n9443_0_0t6
private theorem n9443_0_0j7 : SpanFeatureComponent (atomOwner ⟨9443,by decide⟩) 135 (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) (⟨17775491,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9443_0_0v (by simp) n9443_0_0t7
private theorem n9443_0_0j8 : SpanFeatureComponent (atomOwner ⟨9443,by decide⟩) 135 (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) (⟨17775491,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9443_0_0v (by simp) n9443_0_0t8
private theorem n9443_0_0j9 : SpanFeatureComponent (atomOwner ⟨9443,by decide⟩) 135 (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) (⟨17775491,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9443_0_0v (by simp) n9443_0_0t9
private theorem n9443_0_0j4 : SpanFeatureComponent (atomOwner ⟨9443,by decide⟩) 135 (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) (⟨17775491,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9443_valid endpointValue9444_valid endpointPass9443_4
private theorem n9443_0_0j10 : SpanFeatureComponent (atomOwner ⟨9443,by decide⟩) 135 (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) (⟨17775491,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9443_valid endpointValue9444_valid endpointPass9443_10
theorem atomReplay9443 : Numerics.SpanFeatureBounds (atomOwner ⟨9443,by decide⟩) (atomSpan ⟨9443,by decide⟩) (atomLeft ⟨9443,by decide⟩) (atomRight ⟨9443,by decide⟩) := by
  have hs : atomSpan ⟨9443,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9443,by decide⟩ = (⟨30715616701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9443,by decide⟩ = (⟨17775491,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9443_0_0j0
  · exact n9443_0_0j1
  · exact n9443_0_0j2
  · exact n9443_0_0j3
  · exact n9443_0_0j4
  · exact n9443_0_0j5
  · exact n9443_0_0j6
  · exact n9443_0_0j7
  · exact n9443_0_0j8
  · exact n9443_0_0j9
  · exact n9443_0_0j10
private theorem n9444_0_0j0 : SpanFeatureComponent (atomOwner ⟨9444,by decide⟩) 135 (⟨17775491,26214400,by decide,by decide⟩ : ℚ) (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9444_0_0v (by simp) n9444_0_0t0
private theorem n9444_0_0j1 : SpanFeatureComponent (atomOwner ⟨9444,by decide⟩) 135 (⟨17775491,26214400,by decide,by decide⟩ : ℚ) (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9444_0_0v (by simp) n9444_0_0t1
private theorem n9444_0_0j2 : SpanFeatureComponent (atomOwner ⟨9444,by decide⟩) 135 (⟨17775491,26214400,by decide,by decide⟩ : ℚ) (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9444_0_0v (by simp) n9444_0_0t2
private theorem n9444_0_0j3 : SpanFeatureComponent (atomOwner ⟨9444,by decide⟩) 135 (⟨17775491,26214400,by decide,by decide⟩ : ℚ) (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9444_0_0v (by simp) n9444_0_0t3
private theorem n9444_0_0j5 : SpanFeatureComponent (atomOwner ⟨9444,by decide⟩) 135 (⟨17775491,26214400,by decide,by decide⟩ : ℚ) (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9444_0_0v (by simp) n9444_0_0t5
private theorem n9444_0_0j6 : SpanFeatureComponent (atomOwner ⟨9444,by decide⟩) 135 (⟨17775491,26214400,by decide,by decide⟩ : ℚ) (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9444_0_0v (fun _ => activeSpan135) n9444_0_0t6
private theorem n9444_0_0j7 : SpanFeatureComponent (atomOwner ⟨9444,by decide⟩) 135 (⟨17775491,26214400,by decide,by decide⟩ : ℚ) (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9444_0_0v (by simp) n9444_0_0t7
private theorem n9444_0_0j8 : SpanFeatureComponent (atomOwner ⟨9444,by decide⟩) 135 (⟨17775491,26214400,by decide,by decide⟩ : ℚ) (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9444_0_0v (by simp) n9444_0_0t8
private theorem n9444_0_0j9 : SpanFeatureComponent (atomOwner ⟨9444,by decide⟩) 135 (⟨17775491,26214400,by decide,by decide⟩ : ℚ) (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9444_0_0v (by simp) n9444_0_0t9
private theorem n9444_0_0j4 : SpanFeatureComponent (atomOwner ⟨9444,by decide⟩) 135 (⟨17775491,26214400,by decide,by decide⟩ : ℚ) (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9444_valid endpointValue9445_valid endpointPass9444_4
private theorem n9444_0_0j10 : SpanFeatureComponent (atomOwner ⟨9444,by decide⟩) 135 (⟨17775491,26214400,by decide,by decide⟩ : ℚ) (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9444_valid endpointValue9445_valid endpointPass9444_10
theorem atomReplay9444 : Numerics.SpanFeatureBounds (atomOwner ⟨9444,by decide⟩) (atomSpan ⟨9444,by decide⟩) (atomLeft ⟨9444,by decide⟩) (atomRight ⟨9444,by decide⟩) := by
  have hs : atomSpan ⟨9444,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9444,by decide⟩ = (⟨17775491,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9444,by decide⟩ = (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9444_0_0j0
  · exact n9444_0_0j1
  · exact n9444_0_0j2
  · exact n9444_0_0j3
  · exact n9444_0_0j4
  · exact n9444_0_0j5
  · exact n9444_0_0j6
  · exact n9444_0_0j7
  · exact n9444_0_0j8
  · exact n9444_0_0j9
  · exact n9444_0_0j10
private theorem n9445_0_0j0 : SpanFeatureComponent (atomOwner ⟨9445,by decide⟩) 135 (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9445_0_0v (by simp) n9445_0_0t0
private theorem n9445_0_0j1 : SpanFeatureComponent (atomOwner ⟨9445,by decide⟩) 135 (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9445_0_0v (by simp) n9445_0_0t1
private theorem n9445_0_0j2 : SpanFeatureComponent (atomOwner ⟨9445,by decide⟩) 135 (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9445_0_0v (by simp) n9445_0_0t2
private theorem n9445_0_0j3 : SpanFeatureComponent (atomOwner ⟨9445,by decide⟩) 135 (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9445_0_0v (by simp) n9445_0_0t3
private theorem n9445_0_0j5 : SpanFeatureComponent (atomOwner ⟨9445,by decide⟩) 135 (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9445_0_0v (by simp) n9445_0_0t5
private theorem n9445_0_0j6 : SpanFeatureComponent (atomOwner ⟨9445,by decide⟩) 135 (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9445_0_0v (fun _ => activeSpan135) n9445_0_0t6
private theorem n9445_0_0j7 : SpanFeatureComponent (atomOwner ⟨9445,by decide⟩) 135 (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9445_0_0v (by simp) n9445_0_0t7
private theorem n9445_0_0j8 : SpanFeatureComponent (atomOwner ⟨9445,by decide⟩) 135 (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9445_0_0v (by simp) n9445_0_0t8
private theorem n9445_0_0j9 : SpanFeatureComponent (atomOwner ⟨9445,by decide⟩) 135 (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9445_0_0v (by simp) n9445_0_0t9
private theorem n9445_0_0j4 : SpanFeatureComponent (atomOwner ⟨9445,by decide⟩) 135 (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9445_valid endpointValue9446_valid endpointPass9445_4
private theorem n9445_0_0j10 : SpanFeatureComponent (atomOwner ⟨9445,by decide⟩) 135 (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9445_valid endpointValue9446_valid endpointPass9445_10
theorem atomReplay9445 : Numerics.SpanFeatureBounds (atomOwner ⟨9445,by decide⟩) (atomSpan ⟨9445,by decide⟩) (atomLeft ⟨9445,by decide⟩) (atomRight ⟨9445,by decide⟩) := by
  have hs : atomSpan ⟨9445,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9445,by decide⟩ = (⟨6143295967,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9445,by decide⟩ = (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9445_0_0j0
  · exact n9445_0_0j1
  · exact n9445_0_0j2
  · exact n9445_0_0j3
  · exact n9445_0_0j4
  · exact n9445_0_0j5
  · exact n9445_0_0j6
  · exact n9445_0_0j7
  · exact n9445_0_0j8
  · exact n9445_0_0j9
  · exact n9445_0_0j10
private theorem n9446_0_0j0 : SpanFeatureComponent (atomOwner ⟨9446,by decide⟩) 135 (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) (⟨227535863,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9446_0_0v (by simp) n9446_0_0t0
private theorem n9446_0_0j1 : SpanFeatureComponent (atomOwner ⟨9446,by decide⟩) 135 (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) (⟨227535863,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9446_0_0v (by simp) n9446_0_0t1
private theorem n9446_0_0j2 : SpanFeatureComponent (atomOwner ⟨9446,by decide⟩) 135 (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) (⟨227535863,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9446_0_0v (by simp) n9446_0_0t2
private theorem n9446_0_0j3 : SpanFeatureComponent (atomOwner ⟨9446,by decide⟩) 135 (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) (⟨227535863,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9446_0_0v (by simp) n9446_0_0t3
private theorem n9446_0_0j5 : SpanFeatureComponent (atomOwner ⟨9446,by decide⟩) 135 (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) (⟨227535863,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9446_0_0v (by simp) n9446_0_0t5
private theorem n9446_0_0j6 : SpanFeatureComponent (atomOwner ⟨9446,by decide⟩) 135 (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) (⟨227535863,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9446_0_0v (fun _ => activeSpan135) n9446_0_0t6
private theorem n9446_0_0j7 : SpanFeatureComponent (atomOwner ⟨9446,by decide⟩) 135 (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) (⟨227535863,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9446_0_0v (by simp) n9446_0_0t7
private theorem n9446_0_0j8 : SpanFeatureComponent (atomOwner ⟨9446,by decide⟩) 135 (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) (⟨227535863,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9446_0_0v (by simp) n9446_0_0t8
private theorem n9446_0_0j9 : SpanFeatureComponent (atomOwner ⟨9446,by decide⟩) 135 (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) (⟨227535863,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9446_0_0v (by simp) n9446_0_0t9
private theorem n9446_0_0j4 : SpanFeatureComponent (atomOwner ⟨9446,by decide⟩) 135 (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) (⟨227535863,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9446_valid endpointValue9447_valid endpointPass9446_4
private theorem n9446_0_0j10 : SpanFeatureComponent (atomOwner ⟨9446,by decide⟩) 135 (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) (⟨227535863,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9446_valid endpointValue9447_valid endpointPass9446_10
theorem atomReplay9446 : Numerics.SpanFeatureBounds (atomOwner ⟨9446,by decide⟩) (atomSpan ⟨9446,by decide⟩) (atomLeft ⟨9446,by decide⟩) (atomRight ⟨9446,by decide⟩) := by
  have hs : atomSpan ⟨9446,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9446,by decide⟩ = (⟨3839613857,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9446,by decide⟩ = (⟨227535863,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9446_0_0j0
  · exact n9446_0_0j1
  · exact n9446_0_0j2
  · exact n9446_0_0j3
  · exact n9446_0_0j4
  · exact n9446_0_0j5
  · exact n9446_0_0j6
  · exact n9446_0_0j7
  · exact n9446_0_0j8
  · exact n9446_0_0j9
  · exact n9446_0_0j10
private theorem n9447_0_0j0 : SpanFeatureComponent (atomOwner ⟨9447,by decide⟩) 135 (⟨227535863,335544320,by decide,by decide⟩ : ℚ) (⟨117179,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9447_0_0v (by simp) n9447_0_0t0
private theorem n9447_0_0j1 : SpanFeatureComponent (atomOwner ⟨9447,by decide⟩) 135 (⟨227535863,335544320,by decide,by decide⟩ : ℚ) (⟨117179,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9447_0_0v (by simp) n9447_0_0t1
private theorem n9447_0_0j2 : SpanFeatureComponent (atomOwner ⟨9447,by decide⟩) 135 (⟨227535863,335544320,by decide,by decide⟩ : ℚ) (⟨117179,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9447_0_0v (by simp) n9447_0_0t2
private theorem n9447_0_0j3 : SpanFeatureComponent (atomOwner ⟨9447,by decide⟩) 135 (⟨227535863,335544320,by decide,by decide⟩ : ℚ) (⟨117179,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9447_0_0v (by simp) n9447_0_0t3
private theorem n9447_0_0j5 : SpanFeatureComponent (atomOwner ⟨9447,by decide⟩) 135 (⟨227535863,335544320,by decide,by decide⟩ : ℚ) (⟨117179,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9447_0_0v (by simp) n9447_0_0t5
private theorem n9447_0_0j6 : SpanFeatureComponent (atomOwner ⟨9447,by decide⟩) 135 (⟨227535863,335544320,by decide,by decide⟩ : ℚ) (⟨117179,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9447_0_0v (fun _ => activeSpan135) n9447_0_0t6
private theorem n9447_0_0j7 : SpanFeatureComponent (atomOwner ⟨9447,by decide⟩) 135 (⟨227535863,335544320,by decide,by decide⟩ : ℚ) (⟨117179,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9447_0_0v (by simp) n9447_0_0t7
private theorem n9447_0_0j8 : SpanFeatureComponent (atomOwner ⟨9447,by decide⟩) 135 (⟨227535863,335544320,by decide,by decide⟩ : ℚ) (⟨117179,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9447_0_0v (by simp) n9447_0_0t8
private theorem n9447_0_0j9 : SpanFeatureComponent (atomOwner ⟨9447,by decide⟩) 135 (⟨227535863,335544320,by decide,by decide⟩ : ℚ) (⟨117179,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9447_0_0v (by simp) n9447_0_0t9
private theorem n9447_0_0j4 : SpanFeatureComponent (atomOwner ⟨9447,by decide⟩) 135 (⟨227535863,335544320,by decide,by decide⟩ : ℚ) (⟨117179,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9447_valid endpointValue9448_valid endpointPass9447_4
private theorem n9447_0_0j10 : SpanFeatureComponent (atomOwner ⟨9447,by decide⟩) 135 (⟨227535863,335544320,by decide,by decide⟩ : ℚ) (⟨117179,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9447_valid endpointValue9448_valid endpointPass9447_10
theorem atomReplay9447 : Numerics.SpanFeatureBounds (atomOwner ⟨9447,by decide⟩) (atomSpan ⟨9447,by decide⟩) (atomLeft ⟨9447,by decide⟩) (atomRight ⟨9447,by decide⟩) := by
  have hs : atomSpan ⟨9447,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9447,by decide⟩ = (⟨227535863,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9447,by decide⟩ = (⟨117179,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9447_0_0j0
  · exact n9447_0_0j1
  · exact n9447_0_0j2
  · exact n9447_0_0j3
  · exact n9447_0_0j4
  · exact n9447_0_0j5
  · exact n9447_0_0j6
  · exact n9447_0_0j7
  · exact n9447_0_0j8
  · exact n9447_0_0j9
  · exact n9447_0_0j10
private theorem n9448_0_0j0 : SpanFeatureComponent (atomOwner ⟨9448,by decide⟩) 135 (⟨117179,172800,by decide,by decide⟩ : ℚ) (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9448_0_0v (by simp) n9448_0_0t0
private theorem n9448_0_0j1 : SpanFeatureComponent (atomOwner ⟨9448,by decide⟩) 135 (⟨117179,172800,by decide,by decide⟩ : ℚ) (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9448_0_0v (by simp) n9448_0_0t1
private theorem n9448_0_0j2 : SpanFeatureComponent (atomOwner ⟨9448,by decide⟩) 135 (⟨117179,172800,by decide,by decide⟩ : ℚ) (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9448_0_0v (by simp) n9448_0_0t2
private theorem n9448_0_0j3 : SpanFeatureComponent (atomOwner ⟨9448,by decide⟩) 135 (⟨117179,172800,by decide,by decide⟩ : ℚ) (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9448_0_0v (by simp) n9448_0_0t3
private theorem n9448_0_0j5 : SpanFeatureComponent (atomOwner ⟨9448,by decide⟩) 135 (⟨117179,172800,by decide,by decide⟩ : ℚ) (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9448_0_0v (by simp) n9448_0_0t5
private theorem n9448_0_0j6 : SpanFeatureComponent (atomOwner ⟨9448,by decide⟩) 135 (⟨117179,172800,by decide,by decide⟩ : ℚ) (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9448_0_0v (fun _ => activeSpan135) n9448_0_0t6
private theorem n9448_0_0j7 : SpanFeatureComponent (atomOwner ⟨9448,by decide⟩) 135 (⟨117179,172800,by decide,by decide⟩ : ℚ) (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9448_0_0v (by simp) n9448_0_0t7
private theorem n9448_0_0j8 : SpanFeatureComponent (atomOwner ⟨9448,by decide⟩) 135 (⟨117179,172800,by decide,by decide⟩ : ℚ) (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9448_0_0v (by simp) n9448_0_0t8
private theorem n9448_0_0j9 : SpanFeatureComponent (atomOwner ⟨9448,by decide⟩) 135 (⟨117179,172800,by decide,by decide⟩ : ℚ) (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9448_0_0v (by simp) n9448_0_0t9
private theorem n9448_0_0j4 : SpanFeatureComponent (atomOwner ⟨9448,by decide⟩) 135 (⟨117179,172800,by decide,by decide⟩ : ℚ) (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9448_valid endpointValue9449_valid endpointPass9448_4
private theorem n9448_0_0j10 : SpanFeatureComponent (atomOwner ⟨9448,by decide⟩) 135 (⟨117179,172800,by decide,by decide⟩ : ℚ) (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9448_valid endpointValue9449_valid endpointPass9448_10
theorem atomReplay9448 : Numerics.SpanFeatureBounds (atomOwner ⟨9448,by decide⟩) (atomSpan ⟨9448,by decide⟩) (atomLeft ⟨9448,by decide⟩) (atomRight ⟨9448,by decide⟩) := by
  have hs : atomSpan ⟨9448,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9448,by decide⟩ = (⟨117179,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9448,by decide⟩ = (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9448_0_0j0
  · exact n9448_0_0j1
  · exact n9448_0_0j2
  · exact n9448_0_0j3
  · exact n9448_0_0j4
  · exact n9448_0_0j5
  · exact n9448_0_0j6
  · exact n9448_0_0j7
  · exact n9448_0_0j8
  · exact n9448_0_0j9
  · exact n9448_0_0j10
private theorem n9449_0_0j0 : SpanFeatureComponent (atomOwner ⟨9449,by decide⟩) 135 (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) (⟨28443177,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9449_0_0v (by simp) n9449_0_0t0
private theorem n9449_0_0j1 : SpanFeatureComponent (atomOwner ⟨9449,by decide⟩) 135 (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) (⟨28443177,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9449_0_0v (by simp) n9449_0_0t1
private theorem n9449_0_0j2 : SpanFeatureComponent (atomOwner ⟨9449,by decide⟩) 135 (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) (⟨28443177,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9449_0_0v (by simp) n9449_0_0t2
private theorem n9449_0_0j3 : SpanFeatureComponent (atomOwner ⟨9449,by decide⟩) 135 (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) (⟨28443177,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9449_0_0v (by simp) n9449_0_0t3
private theorem n9449_0_0j5 : SpanFeatureComponent (atomOwner ⟨9449,by decide⟩) 135 (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) (⟨28443177,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9449_0_0v (by simp) n9449_0_0t5
private theorem n9449_0_0j6 : SpanFeatureComponent (atomOwner ⟨9449,by decide⟩) 135 (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) (⟨28443177,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9449_0_0v (fun _ => activeSpan135) n9449_0_0t6
private theorem n9449_0_0j7 : SpanFeatureComponent (atomOwner ⟨9449,by decide⟩) 135 (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) (⟨28443177,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9449_0_0v (by simp) n9449_0_0t7
private theorem n9449_0_0j8 : SpanFeatureComponent (atomOwner ⟨9449,by decide⟩) 135 (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) (⟨28443177,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9449_0_0v (by simp) n9449_0_0t8
private theorem n9449_0_0j9 : SpanFeatureComponent (atomOwner ⟨9449,by decide⟩) 135 (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) (⟨28443177,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9449_0_0v (by simp) n9449_0_0t9
private theorem n9449_0_0j4 : SpanFeatureComponent (atomOwner ⟨9449,by decide⟩) 135 (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) (⟨28443177,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9449_valid endpointValue9450_valid endpointPass9449_4
private theorem n9449_0_0j10 : SpanFeatureComponent (atomOwner ⟨9449,by decide⟩) 135 (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) (⟨28443177,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9449_valid endpointValue9450_valid endpointPass9449_10
theorem atomReplay9449 : Numerics.SpanFeatureBounds (atomOwner ⟨9449,by decide⟩) (atomSpan ⟨9449,by decide⟩) (atomLeft ⟨9449,by decide⟩) (atomRight ⟨9449,by decide⟩) := by
  have hs : atomSpan ⟨9449,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9449,by decide⟩ = (⟨30718201663,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9449,by decide⟩ = (⟨28443177,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9449_0_0j0
  · exact n9449_0_0j1
  · exact n9449_0_0j2
  · exact n9449_0_0j3
  · exact n9449_0_0j4
  · exact n9449_0_0j5
  · exact n9449_0_0j6
  · exact n9449_0_0j7
  · exact n9449_0_0j8
  · exact n9449_0_0j9
  · exact n9449_0_0j10
private theorem n9450_0_0j0 : SpanFeatureComponent (atomOwner ⟨9450,by decide⟩) 135 (⟨28443177,41943040,by decide,by decide⟩ : ℚ) (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9450_0_0v (by simp) n9450_0_0t0
private theorem n9450_0_0j1 : SpanFeatureComponent (atomOwner ⟨9450,by decide⟩) 135 (⟨28443177,41943040,by decide,by decide⟩ : ℚ) (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9450_0_0v (by simp) n9450_0_0t1
private theorem n9450_0_0j2 : SpanFeatureComponent (atomOwner ⟨9450,by decide⟩) 135 (⟨28443177,41943040,by decide,by decide⟩ : ℚ) (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9450_0_0v (by simp) n9450_0_0t2
private theorem n9450_0_0j3 : SpanFeatureComponent (atomOwner ⟨9450,by decide⟩) 135 (⟨28443177,41943040,by decide,by decide⟩ : ℚ) (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9450_0_0v (by simp) n9450_0_0t3
private theorem n9450_0_0j5 : SpanFeatureComponent (atomOwner ⟨9450,by decide⟩) 135 (⟨28443177,41943040,by decide,by decide⟩ : ℚ) (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9450_0_0v (by simp) n9450_0_0t5
private theorem n9450_0_0j6 : SpanFeatureComponent (atomOwner ⟨9450,by decide⟩) 135 (⟨28443177,41943040,by decide,by decide⟩ : ℚ) (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9450_0_0v (fun _ => activeSpan135) n9450_0_0t6
private theorem n9450_0_0j7 : SpanFeatureComponent (atomOwner ⟨9450,by decide⟩) 135 (⟨28443177,41943040,by decide,by decide⟩ : ℚ) (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9450_0_0v (by simp) n9450_0_0t7
private theorem n9450_0_0j8 : SpanFeatureComponent (atomOwner ⟨9450,by decide⟩) 135 (⟨28443177,41943040,by decide,by decide⟩ : ℚ) (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9450_0_0v (by simp) n9450_0_0t8
private theorem n9450_0_0j9 : SpanFeatureComponent (atomOwner ⟨9450,by decide⟩) 135 (⟨28443177,41943040,by decide,by decide⟩ : ℚ) (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9450_0_0v (by simp) n9450_0_0t9
private theorem n9450_0_0j4 : SpanFeatureComponent (atomOwner ⟨9450,by decide⟩) 135 (⟨28443177,41943040,by decide,by decide⟩ : ℚ) (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9450_valid endpointValue9451_valid endpointPass9450_4
private theorem n9450_0_0j10 : SpanFeatureComponent (atomOwner ⟨9450,by decide⟩) 135 (⟨28443177,41943040,by decide,by decide⟩ : ℚ) (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9450_valid endpointValue9451_valid endpointPass9450_10
theorem atomReplay9450 : Numerics.SpanFeatureBounds (atomOwner ⟨9450,by decide⟩) (atomSpan ⟨9450,by decide⟩) (atomLeft ⟨9450,by decide⟩) (atomRight ⟨9450,by decide⟩) := by
  have hs : atomSpan ⟨9450,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9450,by decide⟩ = (⟨28443177,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9450,by decide⟩ = (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9450_0_0j0
  · exact n9450_0_0j1
  · exact n9450_0_0j2
  · exact n9450_0_0j3
  · exact n9450_0_0j4
  · exact n9450_0_0j5
  · exact n9450_0_0j6
  · exact n9450_0_0j7
  · exact n9450_0_0j8
  · exact n9450_0_0j9
  · exact n9450_0_0j10
private theorem n9451_0_0j0 : SpanFeatureComponent (atomOwner ⟨9451,by decide⟩) 135 (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) (⟨95998403,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9451_0_0v (by simp) n9451_0_0t0
private theorem n9451_0_0j1 : SpanFeatureComponent (atomOwner ⟨9451,by decide⟩) 135 (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) (⟨95998403,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9451_0_0v (by simp) n9451_0_0t1
private theorem n9451_0_0j2 : SpanFeatureComponent (atomOwner ⟨9451,by decide⟩) 135 (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) (⟨95998403,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9451_0_0v (by simp) n9451_0_0t2
private theorem n9451_0_0j3 : SpanFeatureComponent (atomOwner ⟨9451,by decide⟩) 135 (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) (⟨95998403,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9451_0_0v (by simp) n9451_0_0t3
private theorem n9451_0_0j5 : SpanFeatureComponent (atomOwner ⟨9451,by decide⟩) 135 (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) (⟨95998403,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9451_0_0v (by simp) n9451_0_0t5
private theorem n9451_0_0j6 : SpanFeatureComponent (atomOwner ⟨9451,by decide⟩) 135 (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) (⟨95998403,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9451_0_0v (fun _ => activeSpan135) n9451_0_0t6
private theorem n9451_0_0j7 : SpanFeatureComponent (atomOwner ⟨9451,by decide⟩) 135 (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) (⟨95998403,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9451_0_0v (by simp) n9451_0_0t7
private theorem n9451_0_0j8 : SpanFeatureComponent (atomOwner ⟨9451,by decide⟩) 135 (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) (⟨95998403,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9451_0_0v (by simp) n9451_0_0t8
private theorem n9451_0_0j9 : SpanFeatureComponent (atomOwner ⟨9451,by decide⟩) 135 (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) (⟨95998403,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9451_0_0v (by simp) n9451_0_0t9
private theorem n9451_0_0j4 : SpanFeatureComponent (atomOwner ⟨9451,by decide⟩) 135 (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) (⟨95998403,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9451_valid endpointValue9452_valid endpointPass9451_4
private theorem n9451_0_0j10 : SpanFeatureComponent (atomOwner ⟨9451,by decide⟩) 135 (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) (⟨95998403,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9451_valid endpointValue9452_valid endpointPass9451_10
theorem atomReplay9451 : Numerics.SpanFeatureBounds (atomOwner ⟨9451,by decide⟩) (atomSpan ⟨9451,by decide⟩) (atomLeft ⟨9451,by decide⟩) (atomRight ⟨9451,by decide⟩) := by
  have hs : atomSpan ⟨9451,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9451,by decide⟩ = (⟨30719060261,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9451,by decide⟩ = (⟨95998403,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9451_0_0j0
  · exact n9451_0_0j1
  · exact n9451_0_0j2
  · exact n9451_0_0j3
  · exact n9451_0_0j4
  · exact n9451_0_0j5
  · exact n9451_0_0j6
  · exact n9451_0_0j7
  · exact n9451_0_0j8
  · exact n9451_0_0j9
  · exact n9451_0_0j10
private theorem n9452_0_0j0 : SpanFeatureComponent (atomOwner ⟨9452,by decide⟩) 135 (⟨95998403,141557760,by decide,by decide⟩ : ℚ) (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9452_0_0v (by simp) n9452_0_0t0
private theorem n9452_0_0j1 : SpanFeatureComponent (atomOwner ⟨9452,by decide⟩) 135 (⟨95998403,141557760,by decide,by decide⟩ : ℚ) (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9452_0_0v (by simp) n9452_0_0t1
private theorem n9452_0_0j2 : SpanFeatureComponent (atomOwner ⟨9452,by decide⟩) 135 (⟨95998403,141557760,by decide,by decide⟩ : ℚ) (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9452_0_0v (by simp) n9452_0_0t2
private theorem n9452_0_0j3 : SpanFeatureComponent (atomOwner ⟨9452,by decide⟩) 135 (⟨95998403,141557760,by decide,by decide⟩ : ℚ) (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9452_0_0v (by simp) n9452_0_0t3
private theorem n9452_0_0j5 : SpanFeatureComponent (atomOwner ⟨9452,by decide⟩) 135 (⟨95998403,141557760,by decide,by decide⟩ : ℚ) (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9452_0_0v (by simp) n9452_0_0t5
private theorem n9452_0_0j6 : SpanFeatureComponent (atomOwner ⟨9452,by decide⟩) 135 (⟨95998403,141557760,by decide,by decide⟩ : ℚ) (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9452_0_0v (fun _ => activeSpan135) n9452_0_0t6
private theorem n9452_0_0j7 : SpanFeatureComponent (atomOwner ⟨9452,by decide⟩) 135 (⟨95998403,141557760,by decide,by decide⟩ : ℚ) (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9452_0_0v (by simp) n9452_0_0t7
private theorem n9452_0_0j8 : SpanFeatureComponent (atomOwner ⟨9452,by decide⟩) 135 (⟨95998403,141557760,by decide,by decide⟩ : ℚ) (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9452_0_0v (by simp) n9452_0_0t8
private theorem n9452_0_0j9 : SpanFeatureComponent (atomOwner ⟨9452,by decide⟩) 135 (⟨95998403,141557760,by decide,by decide⟩ : ℚ) (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9452_0_0v (by simp) n9452_0_0t9
private theorem n9452_0_0j4 : SpanFeatureComponent (atomOwner ⟨9452,by decide⟩) 135 (⟨95998403,141557760,by decide,by decide⟩ : ℚ) (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9452_valid endpointValue9453_valid endpointPass9452_4
private theorem n9452_0_0j10 : SpanFeatureComponent (atomOwner ⟨9452,by decide⟩) 135 (⟨95998403,141557760,by decide,by decide⟩ : ℚ) (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9452_valid endpointValue9453_valid endpointPass9452_10
theorem atomReplay9452 : Numerics.SpanFeatureBounds (atomOwner ⟨9452,by decide⟩) (atomSpan ⟨9452,by decide⟩) (atomLeft ⟨9452,by decide⟩) (atomRight ⟨9452,by decide⟩) := by
  have hs : atomSpan ⟨9452,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9452,by decide⟩ = (⟨95998403,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9452,by decide⟩ = (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9452_0_0j0
  · exact n9452_0_0j1
  · exact n9452_0_0j2
  · exact n9452_0_0j3
  · exact n9452_0_0j4
  · exact n9452_0_0j5
  · exact n9452_0_0j6
  · exact n9452_0_0j7
  · exact n9452_0_0j8
  · exact n9452_0_0j9
  · exact n9452_0_0j10
private theorem n9453_0_0j0 : SpanFeatureComponent (atomOwner ⟨9453,by decide⟩) 135 (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9453_0_0v (by simp) n9453_0_0t0
private theorem n9453_0_0j1 : SpanFeatureComponent (atomOwner ⟨9453,by decide⟩) 135 (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9453_0_0v (by simp) n9453_0_0t1
private theorem n9453_0_0j2 : SpanFeatureComponent (atomOwner ⟨9453,by decide⟩) 135 (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9453_0_0v (by simp) n9453_0_0t2
private theorem n9453_0_0j3 : SpanFeatureComponent (atomOwner ⟨9453,by decide⟩) 135 (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9453_0_0v (by simp) n9453_0_0t3
private theorem n9453_0_0j5 : SpanFeatureComponent (atomOwner ⟨9453,by decide⟩) 135 (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9453_0_0v (by simp) n9453_0_0t5
private theorem n9453_0_0j6 : SpanFeatureComponent (atomOwner ⟨9453,by decide⟩) 135 (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9453_0_0v (fun _ => activeSpan135) n9453_0_0t6
private theorem n9453_0_0j7 : SpanFeatureComponent (atomOwner ⟨9453,by decide⟩) 135 (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9453_0_0v (by simp) n9453_0_0t7
private theorem n9453_0_0j8 : SpanFeatureComponent (atomOwner ⟨9453,by decide⟩) 135 (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9453_0_0v (by simp) n9453_0_0t8
private theorem n9453_0_0j9 : SpanFeatureComponent (atomOwner ⟨9453,by decide⟩) 135 (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9453_0_0v (by simp) n9453_0_0t9
private theorem n9453_0_0j4 : SpanFeatureComponent (atomOwner ⟨9453,by decide⟩) 135 (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9453_valid endpointValue9454_valid endpointPass9453_4
private theorem n9453_0_0j10 : SpanFeatureComponent (atomOwner ⟨9453,by decide⟩) 135 (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9453_valid endpointValue9454_valid endpointPass9453_10
theorem atomReplay9453 : Numerics.SpanFeatureBounds (atomOwner ⟨9453,by decide⟩) (atomSpan ⟨9453,by decide⟩) (atomLeft ⟨9453,by decide⟩) (atomRight ⟨9453,by decide⟩) := by
  have hs : atomSpan ⟨9453,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9453,by decide⟩ = (⟨1137774713,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9453,by decide⟩ = (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9453_0_0j0
  · exact n9453_0_0j1
  · exact n9453_0_0j2
  · exact n9453_0_0j3
  · exact n9453_0_0j4
  · exact n9453_0_0j5
  · exact n9453_0_0j6
  · exact n9453_0_0j7
  · exact n9453_0_0j8
  · exact n9453_0_0j9
  · exact n9453_0_0j10
private theorem n9454_0_0j0 : SpanFeatureComponent (atomOwner ⟨9454,by decide⟩) 135 (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9454_0_0v (by simp) n9454_0_0t0
private theorem n9454_0_0j1 : SpanFeatureComponent (atomOwner ⟨9454,by decide⟩) 135 (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9454_0_0v (by simp) n9454_0_0t1
private theorem n9454_0_0j2 : SpanFeatureComponent (atomOwner ⟨9454,by decide⟩) 135 (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9454_0_0v (by simp) n9454_0_0t2
private theorem n9454_0_0j3 : SpanFeatureComponent (atomOwner ⟨9454,by decide⟩) 135 (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9454_0_0v (by simp) n9454_0_0t3
private theorem n9454_0_0j5 : SpanFeatureComponent (atomOwner ⟨9454,by decide⟩) 135 (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9454_0_0v (by simp) n9454_0_0t5
private theorem n9454_0_0j6 : SpanFeatureComponent (atomOwner ⟨9454,by decide⟩) 135 (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9454_0_0v (fun _ => activeSpan135) n9454_0_0t6
private theorem n9454_0_0j7 : SpanFeatureComponent (atomOwner ⟨9454,by decide⟩) 135 (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9454_0_0v (by simp) n9454_0_0t7
private theorem n9454_0_0j8 : SpanFeatureComponent (atomOwner ⟨9454,by decide⟩) 135 (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9454_0_0v (by simp) n9454_0_0t8
private theorem n9454_0_0j9 : SpanFeatureComponent (atomOwner ⟨9454,by decide⟩) 135 (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9454_0_0v (by simp) n9454_0_0t9
private theorem n9454_0_0j4 : SpanFeatureComponent (atomOwner ⟨9454,by decide⟩) 135 (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9454_valid endpointValue9455_valid endpointPass9454_4
private theorem n9454_0_0j10 : SpanFeatureComponent (atomOwner ⟨9454,by decide⟩) 135 (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9454_valid endpointValue9455_valid endpointPass9454_10
theorem atomReplay9454 : Numerics.SpanFeatureBounds (atomOwner ⟨9454,by decide⟩) (atomSpan ⟨9454,by decide⟩) (atomLeft ⟨9454,by decide⟩) (atomRight ⟨9454,by decide⟩) := by
  have hs : atomSpan ⟨9454,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9454,by decide⟩ = (⟨3840043141,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9454,by decide⟩ = (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9454_0_0j0
  · exact n9454_0_0j1
  · exact n9454_0_0j2
  · exact n9454_0_0j3
  · exact n9454_0_0j4
  · exact n9454_0_0j5
  · exact n9454_0_0j6
  · exact n9454_0_0j7
  · exact n9454_0_0j8
  · exact n9454_0_0j9
  · exact n9454_0_0j10
private theorem n9455_0_0j0 : SpanFeatureComponent (atomOwner ⟨9455,by decide⟩) 135 (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) (⟨2222309,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9455_0_0v (by simp) n9455_0_0t0
private theorem n9455_0_0j1 : SpanFeatureComponent (atomOwner ⟨9455,by decide⟩) 135 (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) (⟨2222309,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9455_0_0v (by simp) n9455_0_0t1
private theorem n9455_0_0j2 : SpanFeatureComponent (atomOwner ⟨9455,by decide⟩) 135 (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) (⟨2222309,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9455_0_0v (by simp) n9455_0_0t2
private theorem n9455_0_0j3 : SpanFeatureComponent (atomOwner ⟨9455,by decide⟩) 135 (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) (⟨2222309,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9455_0_0v (by simp) n9455_0_0t3
private theorem n9455_0_0j5 : SpanFeatureComponent (atomOwner ⟨9455,by decide⟩) 135 (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) (⟨2222309,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9455_0_0v (by simp) n9455_0_0t5
private theorem n9455_0_0j6 : SpanFeatureComponent (atomOwner ⟨9455,by decide⟩) 135 (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) (⟨2222309,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9455_0_0v (fun _ => activeSpan135) n9455_0_0t6
private theorem n9455_0_0j7 : SpanFeatureComponent (atomOwner ⟨9455,by decide⟩) 135 (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) (⟨2222309,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9455_0_0v (by simp) n9455_0_0t7
private theorem n9455_0_0j8 : SpanFeatureComponent (atomOwner ⟨9455,by decide⟩) 135 (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) (⟨2222309,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9455_0_0v (by simp) n9455_0_0t8
private theorem n9455_0_0j9 : SpanFeatureComponent (atomOwner ⟨9455,by decide⟩) 135 (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) (⟨2222309,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9455_0_0v (by simp) n9455_0_0t9
private theorem n9455_0_0j4 : SpanFeatureComponent (atomOwner ⟨9455,by decide⟩) 135 (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) (⟨2222309,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9455_valid endpointValue9456_valid endpointPass9455_4
private theorem n9455_0_0j10 : SpanFeatureComponent (atomOwner ⟨9455,by decide⟩) 135 (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) (⟨2222309,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9455_valid endpointValue9456_valid endpointPass9455_10
theorem atomReplay9455 : Numerics.SpanFeatureBounds (atomOwner ⟨9455,by decide⟩) (atomSpan ⟨9455,by decide⟩) (atomLeft ⟨9455,by decide⟩) (atomRight ⟨9455,by decide⟩) := by
  have hs : atomSpan ⟨9455,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9455,by decide⟩ = (⟨6144154517,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9455,by decide⟩ = (⟨2222309,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9455_0_0j0
  · exact n9455_0_0j1
  · exact n9455_0_0j2
  · exact n9455_0_0j3
  · exact n9455_0_0j4
  · exact n9455_0_0j5
  · exact n9455_0_0j6
  · exact n9455_0_0j7
  · exact n9455_0_0j8
  · exact n9455_0_0j9
  · exact n9455_0_0j10
private theorem n9456_0_0j0 : SpanFeatureComponent (atomOwner ⟨9456,by decide⟩) 135 (⟨2222309,3276800,by decide,by decide⟩ : ℚ) (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9456_0_0v (by simp) n9456_0_0t0
private theorem n9456_0_0j1 : SpanFeatureComponent (atomOwner ⟨9456,by decide⟩) 135 (⟨2222309,3276800,by decide,by decide⟩ : ℚ) (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9456_0_0v (by simp) n9456_0_0t1
private theorem n9456_0_0j2 : SpanFeatureComponent (atomOwner ⟨9456,by decide⟩) 135 (⟨2222309,3276800,by decide,by decide⟩ : ℚ) (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9456_0_0v (by simp) n9456_0_0t2
private theorem n9456_0_0j3 : SpanFeatureComponent (atomOwner ⟨9456,by decide⟩) 135 (⟨2222309,3276800,by decide,by decide⟩ : ℚ) (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9456_0_0v (by simp) n9456_0_0t3
private theorem n9456_0_0j5 : SpanFeatureComponent (atomOwner ⟨9456,by decide⟩) 135 (⟨2222309,3276800,by decide,by decide⟩ : ℚ) (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9456_0_0v (by simp) n9456_0_0t5
private theorem n9456_0_0j6 : SpanFeatureComponent (atomOwner ⟨9456,by decide⟩) 135 (⟨2222309,3276800,by decide,by decide⟩ : ℚ) (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9456_0_0v (fun _ => activeSpan135) n9456_0_0t6
private theorem n9456_0_0j7 : SpanFeatureComponent (atomOwner ⟨9456,by decide⟩) 135 (⟨2222309,3276800,by decide,by decide⟩ : ℚ) (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9456_0_0v (by simp) n9456_0_0t7
private theorem n9456_0_0j8 : SpanFeatureComponent (atomOwner ⟨9456,by decide⟩) 135 (⟨2222309,3276800,by decide,by decide⟩ : ℚ) (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9456_0_0v (by simp) n9456_0_0t8
private theorem n9456_0_0j9 : SpanFeatureComponent (atomOwner ⟨9456,by decide⟩) 135 (⟨2222309,3276800,by decide,by decide⟩ : ℚ) (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9456_0_0v (by simp) n9456_0_0t9
private theorem n9456_0_0j4 : SpanFeatureComponent (atomOwner ⟨9456,by decide⟩) 135 (⟨2222309,3276800,by decide,by decide⟩ : ℚ) (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9456_valid endpointValue9457_valid endpointPass9456_4
private theorem n9456_0_0j10 : SpanFeatureComponent (atomOwner ⟨9456,by decide⟩) 135 (⟨2222309,3276800,by decide,by decide⟩ : ℚ) (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9456_valid endpointValue9457_valid endpointPass9456_10
theorem atomReplay9456 : Numerics.SpanFeatureBounds (atomOwner ⟨9456,by decide⟩) (atomSpan ⟨9456,by decide⟩) (atomLeft ⟨9456,by decide⟩) (atomRight ⟨9456,by decide⟩) := by
  have hs : atomSpan ⟨9456,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9456,by decide⟩ = (⟨2222309,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9456,by decide⟩ = (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9456_0_0j0
  · exact n9456_0_0j1
  · exact n9456_0_0j2
  · exact n9456_0_0j3
  · exact n9456_0_0j4
  · exact n9456_0_0j5
  · exact n9456_0_0j6
  · exact n9456_0_0j7
  · exact n9456_0_0j8
  · exact n9456_0_0j9
  · exact n9456_0_0j10
private theorem n9457_0_0j0 : SpanFeatureComponent (atomOwner ⟨9457,by decide⟩) 135 (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9457_0_0v (by simp) n9457_0_0t0
private theorem n9457_0_0j1 : SpanFeatureComponent (atomOwner ⟨9457,by decide⟩) 135 (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9457_0_0v (by simp) n9457_0_0t1
private theorem n9457_0_0j2 : SpanFeatureComponent (atomOwner ⟨9457,by decide⟩) 135 (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9457_0_0v (by simp) n9457_0_0t2
private theorem n9457_0_0j3 : SpanFeatureComponent (atomOwner ⟨9457,by decide⟩) 135 (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9457_0_0v (by simp) n9457_0_0t3
private theorem n9457_0_0j5 : SpanFeatureComponent (atomOwner ⟨9457,by decide⟩) 135 (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9457_0_0v (by simp) n9457_0_0t5
private theorem n9457_0_0j6 : SpanFeatureComponent (atomOwner ⟨9457,by decide⟩) 135 (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9457_0_0v (fun _ => activeSpan135) n9457_0_0t6
private theorem n9457_0_0j7 : SpanFeatureComponent (atomOwner ⟨9457,by decide⟩) 135 (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9457_0_0v (by simp) n9457_0_0t7
private theorem n9457_0_0j8 : SpanFeatureComponent (atomOwner ⟨9457,by decide⟩) 135 (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9457_0_0v (by simp) n9457_0_0t8
private theorem n9457_0_0j9 : SpanFeatureComponent (atomOwner ⟨9457,by decide⟩) 135 (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9457_0_0v (by simp) n9457_0_0t9
private theorem n9457_0_0j4 : SpanFeatureComponent (atomOwner ⟨9457,by decide⟩) 135 (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9457_valid endpointValue9458_valid endpointPass9457_4
private theorem n9457_0_0j10 : SpanFeatureComponent (atomOwner ⟨9457,by decide⟩) 135 (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9457_valid endpointValue9458_valid endpointPass9457_10
theorem atomReplay9457 : Numerics.SpanFeatureBounds (atomOwner ⟨9457,by decide⟩) (atomSpan ⟨9457,by decide⟩) (atomLeft ⟨9457,by decide⟩) (atomRight ⟨9457,by decide⟩) := by
  have hs : atomSpan ⟨9457,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9457,by decide⟩ = (⟨6144325243,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9457,by decide⟩ = (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9457_0_0j0
  · exact n9457_0_0j1
  · exact n9457_0_0j2
  · exact n9457_0_0j3
  · exact n9457_0_0j4
  · exact n9457_0_0j5
  · exact n9457_0_0j6
  · exact n9457_0_0j7
  · exact n9457_0_0j8
  · exact n9457_0_0j9
  · exact n9457_0_0j10
private theorem n9458_0_0j0 : SpanFeatureComponent (atomOwner ⟨9458,by decide⟩) 135 (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9458_0_0v (by simp) n9458_0_0t0
private theorem n9458_0_0j1 : SpanFeatureComponent (atomOwner ⟨9458,by decide⟩) 135 (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9458_0_0v (by simp) n9458_0_0t1
private theorem n9458_0_0j2 : SpanFeatureComponent (atomOwner ⟨9458,by decide⟩) 135 (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9458_0_0v (by simp) n9458_0_0t2
private theorem n9458_0_0j3 : SpanFeatureComponent (atomOwner ⟨9458,by decide⟩) 135 (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9458_0_0v (by simp) n9458_0_0t3
private theorem n9458_0_0j5 : SpanFeatureComponent (atomOwner ⟨9458,by decide⟩) 135 (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9458_0_0v (by simp) n9458_0_0t5
private theorem n9458_0_0j6 : SpanFeatureComponent (atomOwner ⟨9458,by decide⟩) 135 (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9458_0_0v (fun _ => activeSpan135) n9458_0_0t6
private theorem n9458_0_0j7 : SpanFeatureComponent (atomOwner ⟨9458,by decide⟩) 135 (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9458_0_0v (by simp) n9458_0_0t7
private theorem n9458_0_0j8 : SpanFeatureComponent (atomOwner ⟨9458,by decide⟩) 135 (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9458_0_0v (by simp) n9458_0_0t8
private theorem n9458_0_0j9 : SpanFeatureComponent (atomOwner ⟨9458,by decide⟩) 135 (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9458_0_0v (by simp) n9458_0_0t9
private theorem n9458_0_0j4 : SpanFeatureComponent (atomOwner ⟨9458,by decide⟩) 135 (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9458_valid endpointValue9459_valid endpointPass9458_4
private theorem n9458_0_0j10 : SpanFeatureComponent (atomOwner ⟨9458,by decide⟩) 135 (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9458_valid endpointValue9459_valid endpointPass9458_10
theorem atomReplay9458 : Numerics.SpanFeatureBounds (atomOwner ⟨9458,by decide⟩) (atomSpan ⟨9458,by decide⟩) (atomLeft ⟨9458,by decide⟩) (atomRight ⟨9458,by decide⟩) := by
  have hs : atomSpan ⟨9458,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9458,by decide⟩ = (⟨3840256547,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9458,by decide⟩ = (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9458_0_0j0
  · exact n9458_0_0j1
  · exact n9458_0_0j2
  · exact n9458_0_0j3
  · exact n9458_0_0j4
  · exact n9458_0_0j5
  · exact n9458_0_0j6
  · exact n9458_0_0j7
  · exact n9458_0_0j8
  · exact n9458_0_0j9
  · exact n9458_0_0j10
private theorem n9459_0_0j0 : SpanFeatureComponent (atomOwner ⟨9459,by decide⟩) 135 (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) (⟨96009073,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9459_0_0v (by simp) n9459_0_0t0
private theorem n9459_0_0j1 : SpanFeatureComponent (atomOwner ⟨9459,by decide⟩) 135 (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) (⟨96009073,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9459_0_0v (by simp) n9459_0_0t1
private theorem n9459_0_0j2 : SpanFeatureComponent (atomOwner ⟨9459,by decide⟩) 135 (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) (⟨96009073,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9459_0_0v (by simp) n9459_0_0t2
private theorem n9459_0_0j3 : SpanFeatureComponent (atomOwner ⟨9459,by decide⟩) 135 (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) (⟨96009073,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9459_0_0v (by simp) n9459_0_0t3
private theorem n9459_0_0j5 : SpanFeatureComponent (atomOwner ⟨9459,by decide⟩) 135 (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) (⟨96009073,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9459_0_0v (by simp) n9459_0_0t5
private theorem n9459_0_0j6 : SpanFeatureComponent (atomOwner ⟨9459,by decide⟩) 135 (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) (⟨96009073,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9459_0_0v (fun _ => activeSpan135) n9459_0_0t6
private theorem n9459_0_0j7 : SpanFeatureComponent (atomOwner ⟨9459,by decide⟩) 135 (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) (⟨96009073,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9459_0_0v (by simp) n9459_0_0t7
private theorem n9459_0_0j8 : SpanFeatureComponent (atomOwner ⟨9459,by decide⟩) 135 (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) (⟨96009073,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9459_0_0v (by simp) n9459_0_0t8
private theorem n9459_0_0j9 : SpanFeatureComponent (atomOwner ⟨9459,by decide⟩) 135 (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) (⟨96009073,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9459_0_0v (by simp) n9459_0_0t9
private theorem n9459_0_0j4 : SpanFeatureComponent (atomOwner ⟨9459,by decide⟩) 135 (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) (⟨96009073,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9459_valid endpointValue9460_valid endpointPass9459_4
private theorem n9459_0_0j10 : SpanFeatureComponent (atomOwner ⟨9459,by decide⟩) 135 (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) (⟨96009073,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9459_valid endpointValue9460_valid endpointPass9459_10
theorem atomReplay9459 : Numerics.SpanFeatureBounds (atomOwner ⟨9459,by decide⟩) (atomSpan ⟨9459,by decide⟩) (atomLeft ⟨9459,by decide⟩) (atomRight ⟨9459,by decide⟩) := by
  have hs : atomSpan ⟨9459,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9459,by decide⟩ = (⟨1137869559,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9459,by decide⟩ = (⟨96009073,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9459_0_0j0
  · exact n9459_0_0j1
  · exact n9459_0_0j2
  · exact n9459_0_0j3
  · exact n9459_0_0j4
  · exact n9459_0_0j5
  · exact n9459_0_0j6
  · exact n9459_0_0j7
  · exact n9459_0_0j8
  · exact n9459_0_0j9
  · exact n9459_0_0j10
private theorem n9460_0_0j0 : SpanFeatureComponent (atomOwner ⟨9460,by decide⟩) 135 (⟨96009073,141557760,by decide,by decide⟩ : ℚ) (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9460_0_0v (by simp) n9460_0_0t0
private theorem n9460_0_0j1 : SpanFeatureComponent (atomOwner ⟨9460,by decide⟩) 135 (⟨96009073,141557760,by decide,by decide⟩ : ℚ) (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9460_0_0v (by simp) n9460_0_0t1
private theorem n9460_0_0j2 : SpanFeatureComponent (atomOwner ⟨9460,by decide⟩) 135 (⟨96009073,141557760,by decide,by decide⟩ : ℚ) (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9460_0_0v (by simp) n9460_0_0t2
private theorem n9460_0_0j3 : SpanFeatureComponent (atomOwner ⟨9460,by decide⟩) 135 (⟨96009073,141557760,by decide,by decide⟩ : ℚ) (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9460_0_0v (by simp) n9460_0_0t3
private theorem n9460_0_0j5 : SpanFeatureComponent (atomOwner ⟨9460,by decide⟩) 135 (⟨96009073,141557760,by decide,by decide⟩ : ℚ) (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9460_0_0v (by simp) n9460_0_0t5
private theorem n9460_0_0j6 : SpanFeatureComponent (atomOwner ⟨9460,by decide⟩) 135 (⟨96009073,141557760,by decide,by decide⟩ : ℚ) (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9460_0_0v (fun _ => activeSpan135) n9460_0_0t6
private theorem n9460_0_0j7 : SpanFeatureComponent (atomOwner ⟨9460,by decide⟩) 135 (⟨96009073,141557760,by decide,by decide⟩ : ℚ) (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9460_0_0v (by simp) n9460_0_0t7
private theorem n9460_0_0j8 : SpanFeatureComponent (atomOwner ⟨9460,by decide⟩) 135 (⟨96009073,141557760,by decide,by decide⟩ : ℚ) (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9460_0_0v (by simp) n9460_0_0t8
private theorem n9460_0_0j9 : SpanFeatureComponent (atomOwner ⟨9460,by decide⟩) 135 (⟨96009073,141557760,by decide,by decide⟩ : ℚ) (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9460_0_0v (by simp) n9460_0_0t9
private theorem n9460_0_0j4 : SpanFeatureComponent (atomOwner ⟨9460,by decide⟩) 135 (⟨96009073,141557760,by decide,by decide⟩ : ℚ) (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9460_valid endpointValue9461_valid endpointPass9460_4
private theorem n9460_0_0j10 : SpanFeatureComponent (atomOwner ⟨9460,by decide⟩) 135 (⟨96009073,141557760,by decide,by decide⟩ : ℚ) (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9460_valid endpointValue9461_valid endpointPass9460_10
theorem atomReplay9460 : Numerics.SpanFeatureBounds (atomOwner ⟨9460,by decide⟩) (atomSpan ⟨9460,by decide⟩) (atomLeft ⟨9460,by decide⟩) (atomRight ⟨9460,by decide⟩) := by
  have hs : atomSpan ⟨9460,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9460,by decide⟩ = (⟨96009073,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9460,by decide⟩ = (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9460_0_0j0
  · exact n9460_0_0j1
  · exact n9460_0_0j2
  · exact n9460_0_0j3
  · exact n9460_0_0j4
  · exact n9460_0_0j5
  · exact n9460_0_0j6
  · exact n9460_0_0j7
  · exact n9460_0_0j8
  · exact n9460_0_0j9
  · exact n9460_0_0j10
private theorem n9461_0_0j0 : SpanFeatureComponent (atomOwner ⟨9461,by decide⟩) 135 (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) (⟨28447919,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9461_0_0v (by simp) n9461_0_0t0
private theorem n9461_0_0j1 : SpanFeatureComponent (atomOwner ⟨9461,by decide⟩) 135 (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) (⟨28447919,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9461_0_0v (by simp) n9461_0_0t1
private theorem n9461_0_0j2 : SpanFeatureComponent (atomOwner ⟨9461,by decide⟩) 135 (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) (⟨28447919,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9461_0_0v (by simp) n9461_0_0t2
private theorem n9461_0_0j3 : SpanFeatureComponent (atomOwner ⟨9461,by decide⟩) 135 (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) (⟨28447919,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9461_0_0v (by simp) n9461_0_0t3
private theorem n9461_0_0j5 : SpanFeatureComponent (atomOwner ⟨9461,by decide⟩) 135 (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) (⟨28447919,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9461_0_0v (by simp) n9461_0_0t5
private theorem n9461_0_0j6 : SpanFeatureComponent (atomOwner ⟨9461,by decide⟩) 135 (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) (⟨28447919,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9461_0_0v (fun _ => activeSpan135) n9461_0_0t6
private theorem n9461_0_0j7 : SpanFeatureComponent (atomOwner ⟨9461,by decide⟩) 135 (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) (⟨28447919,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9461_0_0v (by simp) n9461_0_0t7
private theorem n9461_0_0j8 : SpanFeatureComponent (atomOwner ⟨9461,by decide⟩) 135 (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) (⟨28447919,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9461_0_0v (by simp) n9461_0_0t8
private theorem n9461_0_0j9 : SpanFeatureComponent (atomOwner ⟨9461,by decide⟩) 135 (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) (⟨28447919,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9461_0_0v (by simp) n9461_0_0t9
private theorem n9461_0_0j4 : SpanFeatureComponent (atomOwner ⟨9461,by decide⟩) 135 (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) (⟨28447919,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9461_valid endpointValue9462_valid endpointPass9461_4
private theorem n9461_0_0j10 : SpanFeatureComponent (atomOwner ⟨9461,by decide⟩) 135 (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) (⟨28447919,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9461_valid endpointValue9462_valid endpointPass9461_10
theorem atomReplay9461 : Numerics.SpanFeatureBounds (atomOwner ⟨9461,by decide⟩) (atomSpan ⟨9461,by decide⟩) (atomLeft ⟨9461,by decide⟩) (atomRight ⟨9461,by decide⟩) := by
  have hs : atomSpan ⟨9461,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9461,by decide⟩ = (⟨30723328171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9461,by decide⟩ = (⟨28447919,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9461_0_0j0
  · exact n9461_0_0j1
  · exact n9461_0_0j2
  · exact n9461_0_0j3
  · exact n9461_0_0j4
  · exact n9461_0_0j5
  · exact n9461_0_0j6
  · exact n9461_0_0j7
  · exact n9461_0_0j8
  · exact n9461_0_0j9
  · exact n9461_0_0j10
private theorem n9462_0_0j0 : SpanFeatureComponent (atomOwner ⟨9462,by decide⟩) 135 (⟨28447919,41943040,by decide,by decide⟩ : ℚ) (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9462_0_0v (by simp) n9462_0_0t0
private theorem n9462_0_0j1 : SpanFeatureComponent (atomOwner ⟨9462,by decide⟩) 135 (⟨28447919,41943040,by decide,by decide⟩ : ℚ) (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9462_0_0v (by simp) n9462_0_0t1
private theorem n9462_0_0j2 : SpanFeatureComponent (atomOwner ⟨9462,by decide⟩) 135 (⟨28447919,41943040,by decide,by decide⟩ : ℚ) (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9462_0_0v (by simp) n9462_0_0t2
private theorem n9462_0_0j3 : SpanFeatureComponent (atomOwner ⟨9462,by decide⟩) 135 (⟨28447919,41943040,by decide,by decide⟩ : ℚ) (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9462_0_0v (by simp) n9462_0_0t3
private theorem n9462_0_0j5 : SpanFeatureComponent (atomOwner ⟨9462,by decide⟩) 135 (⟨28447919,41943040,by decide,by decide⟩ : ℚ) (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9462_0_0v (by simp) n9462_0_0t5
private theorem n9462_0_0j6 : SpanFeatureComponent (atomOwner ⟨9462,by decide⟩) 135 (⟨28447919,41943040,by decide,by decide⟩ : ℚ) (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9462_0_0v (fun _ => activeSpan135) n9462_0_0t6
private theorem n9462_0_0j7 : SpanFeatureComponent (atomOwner ⟨9462,by decide⟩) 135 (⟨28447919,41943040,by decide,by decide⟩ : ℚ) (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9462_0_0v (by simp) n9462_0_0t7
private theorem n9462_0_0j8 : SpanFeatureComponent (atomOwner ⟨9462,by decide⟩) 135 (⟨28447919,41943040,by decide,by decide⟩ : ℚ) (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9462_0_0v (by simp) n9462_0_0t8
private theorem n9462_0_0j9 : SpanFeatureComponent (atomOwner ⟨9462,by decide⟩) 135 (⟨28447919,41943040,by decide,by decide⟩ : ℚ) (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9462_0_0v (by simp) n9462_0_0t9
private theorem n9462_0_0j4 : SpanFeatureComponent (atomOwner ⟨9462,by decide⟩) 135 (⟨28447919,41943040,by decide,by decide⟩ : ℚ) (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9462_valid endpointValue9463_valid endpointPass9462_4
private theorem n9462_0_0j10 : SpanFeatureComponent (atomOwner ⟨9462,by decide⟩) 135 (⟨28447919,41943040,by decide,by decide⟩ : ℚ) (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9462_valid endpointValue9463_valid endpointPass9462_10
theorem atomReplay9462 : Numerics.SpanFeatureBounds (atomOwner ⟨9462,by decide⟩) (atomSpan ⟨9462,by decide⟩) (atomLeft ⟨9462,by decide⟩) (atomRight ⟨9462,by decide⟩) := by
  have hs : atomSpan ⟨9462,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9462,by decide⟩ = (⟨28447919,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9462,by decide⟩ = (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9462_0_0j0
  · exact n9462_0_0j1
  · exact n9462_0_0j2
  · exact n9462_0_0j3
  · exact n9462_0_0j4
  · exact n9462_0_0j5
  · exact n9462_0_0j6
  · exact n9462_0_0j7
  · exact n9462_0_0j8
  · exact n9462_0_0j9
  · exact n9462_0_0j10
private theorem n9463_0_0j0 : SpanFeatureComponent (atomOwner ⟨9463,by decide⟩) 135 (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) (⟨7501123,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9463_0_0v (by simp) n9463_0_0t0
private theorem n9463_0_0j1 : SpanFeatureComponent (atomOwner ⟨9463,by decide⟩) 135 (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) (⟨7501123,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9463_0_0v (by simp) n9463_0_0t1
private theorem n9463_0_0j2 : SpanFeatureComponent (atomOwner ⟨9463,by decide⟩) 135 (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) (⟨7501123,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9463_0_0v (by simp) n9463_0_0t2
private theorem n9463_0_0j3 : SpanFeatureComponent (atomOwner ⟨9463,by decide⟩) 135 (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) (⟨7501123,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9463_0_0v (by simp) n9463_0_0t3
private theorem n9463_0_0j5 : SpanFeatureComponent (atomOwner ⟨9463,by decide⟩) 135 (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) (⟨7501123,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9463_0_0v (by simp) n9463_0_0t5
private theorem n9463_0_0j6 : SpanFeatureComponent (atomOwner ⟨9463,by decide⟩) 135 (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) (⟨7501123,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9463_0_0v (fun _ => activeSpan135) n9463_0_0t6
private theorem n9463_0_0j7 : SpanFeatureComponent (atomOwner ⟨9463,by decide⟩) 135 (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) (⟨7501123,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9463_0_0v (by simp) n9463_0_0t7
private theorem n9463_0_0j8 : SpanFeatureComponent (atomOwner ⟨9463,by decide⟩) 135 (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) (⟨7501123,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9463_0_0v (by simp) n9463_0_0t8
private theorem n9463_0_0j9 : SpanFeatureComponent (atomOwner ⟨9463,by decide⟩) 135 (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) (⟨7501123,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9463_0_0v (by simp) n9463_0_0t9
private theorem n9463_0_0j4 : SpanFeatureComponent (atomOwner ⟨9463,by decide⟩) 135 (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) (⟨7501123,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9463_valid endpointValue9464_valid endpointPass9463_4
private theorem n9463_0_0j10 : SpanFeatureComponent (atomOwner ⟨9463,by decide⟩) 135 (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) (⟨7501123,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9463_valid endpointValue9464_valid endpointPass9463_10
theorem atomReplay9463 : Numerics.SpanFeatureBounds (atomOwner ⟨9463,by decide⟩) (atomSpan ⟨9463,by decide⟩) (atomLeft ⟨9463,by decide⟩) (atomRight ⟨9463,by decide⟩) := by
  have hs : atomSpan ⟨9463,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9463,by decide⟩ = (⟨30724176401,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9463,by decide⟩ = (⟨7501123,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9463_0_0j0
  · exact n9463_0_0j1
  · exact n9463_0_0j2
  · exact n9463_0_0j3
  · exact n9463_0_0j4
  · exact n9463_0_0j5
  · exact n9463_0_0j6
  · exact n9463_0_0j7
  · exact n9463_0_0j8
  · exact n9463_0_0j9
  · exact n9463_0_0j10
private theorem n9464_0_0j0 : SpanFeatureComponent (atomOwner ⟨9464,by decide⟩) 135 (⟨7501123,11059200,by decide,by decide⟩ : ℚ) (⟨227592761,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9464_0_0v (by simp) n9464_0_0t0
private theorem n9464_0_0j1 : SpanFeatureComponent (atomOwner ⟨9464,by decide⟩) 135 (⟨7501123,11059200,by decide,by decide⟩ : ℚ) (⟨227592761,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9464_0_0v (by simp) n9464_0_0t1
private theorem n9464_0_0j2 : SpanFeatureComponent (atomOwner ⟨9464,by decide⟩) 135 (⟨7501123,11059200,by decide,by decide⟩ : ℚ) (⟨227592761,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9464_0_0v (by simp) n9464_0_0t2
private theorem n9464_0_0j3 : SpanFeatureComponent (atomOwner ⟨9464,by decide⟩) 135 (⟨7501123,11059200,by decide,by decide⟩ : ℚ) (⟨227592761,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9464_0_0v (by simp) n9464_0_0t3
private theorem n9464_0_0j5 : SpanFeatureComponent (atomOwner ⟨9464,by decide⟩) 135 (⟨7501123,11059200,by decide,by decide⟩ : ℚ) (⟨227592761,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9464_0_0v (by simp) n9464_0_0t5
private theorem n9464_0_0j6 : SpanFeatureComponent (atomOwner ⟨9464,by decide⟩) 135 (⟨7501123,11059200,by decide,by decide⟩ : ℚ) (⟨227592761,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9464_0_0v (fun _ => activeSpan135) n9464_0_0t6
private theorem n9464_0_0j7 : SpanFeatureComponent (atomOwner ⟨9464,by decide⟩) 135 (⟨7501123,11059200,by decide,by decide⟩ : ℚ) (⟨227592761,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9464_0_0v (by simp) n9464_0_0t7
private theorem n9464_0_0j8 : SpanFeatureComponent (atomOwner ⟨9464,by decide⟩) 135 (⟨7501123,11059200,by decide,by decide⟩ : ℚ) (⟨227592761,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9464_0_0v (by simp) n9464_0_0t8
private theorem n9464_0_0j9 : SpanFeatureComponent (atomOwner ⟨9464,by decide⟩) 135 (⟨7501123,11059200,by decide,by decide⟩ : ℚ) (⟨227592761,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9464_0_0v (by simp) n9464_0_0t9
private theorem n9464_0_0j4 : SpanFeatureComponent (atomOwner ⟨9464,by decide⟩) 135 (⟨7501123,11059200,by decide,by decide⟩ : ℚ) (⟨227592761,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9464_valid endpointValue9465_valid endpointPass9464_4
private theorem n9464_0_0j10 : SpanFeatureComponent (atomOwner ⟨9464,by decide⟩) 135 (⟨7501123,11059200,by decide,by decide⟩ : ℚ) (⟨227592761,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9464_valid endpointValue9465_valid endpointPass9464_10
theorem atomReplay9464 : Numerics.SpanFeatureBounds (atomOwner ⟨9464,by decide⟩) (atomSpan ⟨9464,by decide⟩) (atomLeft ⟨9464,by decide⟩) (atomRight ⟨9464,by decide⟩) := by
  have hs : atomSpan ⟨9464,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9464,by decide⟩ = (⟨7501123,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9464,by decide⟩ = (⟨227592761,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9464_0_0j0
  · exact n9464_0_0j1
  · exact n9464_0_0j2
  · exact n9464_0_0j3
  · exact n9464_0_0j4
  · exact n9464_0_0j5
  · exact n9464_0_0j6
  · exact n9464_0_0j7
  · exact n9464_0_0j8
  · exact n9464_0_0j9
  · exact n9464_0_0j10
private theorem n9465_0_0j0 : SpanFeatureComponent (atomOwner ⟨9465,by decide⟩) 135 (⟨227592761,335544320,by decide,by decide⟩ : ℚ) (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9465_0_0v (by simp) n9465_0_0t0
private theorem n9465_0_0j1 : SpanFeatureComponent (atomOwner ⟨9465,by decide⟩) 135 (⟨227592761,335544320,by decide,by decide⟩ : ℚ) (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9465_0_0v (by simp) n9465_0_0t1
private theorem n9465_0_0j2 : SpanFeatureComponent (atomOwner ⟨9465,by decide⟩) 135 (⟨227592761,335544320,by decide,by decide⟩ : ℚ) (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9465_0_0v (by simp) n9465_0_0t2
private theorem n9465_0_0j3 : SpanFeatureComponent (atomOwner ⟨9465,by decide⟩) 135 (⟨227592761,335544320,by decide,by decide⟩ : ℚ) (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9465_0_0v (by simp) n9465_0_0t3
private theorem n9465_0_0j5 : SpanFeatureComponent (atomOwner ⟨9465,by decide⟩) 135 (⟨227592761,335544320,by decide,by decide⟩ : ℚ) (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9465_0_0v (by simp) n9465_0_0t5
private theorem n9465_0_0j6 : SpanFeatureComponent (atomOwner ⟨9465,by decide⟩) 135 (⟨227592761,335544320,by decide,by decide⟩ : ℚ) (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9465_0_0v (fun _ => activeSpan135) n9465_0_0t6
private theorem n9465_0_0j7 : SpanFeatureComponent (atomOwner ⟨9465,by decide⟩) 135 (⟨227592761,335544320,by decide,by decide⟩ : ℚ) (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9465_0_0v (by simp) n9465_0_0t7
private theorem n9465_0_0j8 : SpanFeatureComponent (atomOwner ⟨9465,by decide⟩) 135 (⟨227592761,335544320,by decide,by decide⟩ : ℚ) (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9465_0_0v (by simp) n9465_0_0t8
private theorem n9465_0_0j9 : SpanFeatureComponent (atomOwner ⟨9465,by decide⟩) 135 (⟨227592761,335544320,by decide,by decide⟩ : ℚ) (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9465_0_0v (by simp) n9465_0_0t9
private theorem n9465_0_0j4 : SpanFeatureComponent (atomOwner ⟨9465,by decide⟩) 135 (⟨227592761,335544320,by decide,by decide⟩ : ℚ) (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9465_valid endpointValue9466_valid endpointPass9465_4
private theorem n9465_0_0j10 : SpanFeatureComponent (atomOwner ⟨9465,by decide⟩) 135 (⟨227592761,335544320,by decide,by decide⟩ : ℚ) (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9465_valid endpointValue9466_valid endpointPass9465_10
theorem atomReplay9465 : Numerics.SpanFeatureBounds (atomOwner ⟨9465,by decide⟩) (atomSpan ⟨9465,by decide⟩) (atomLeft ⟨9465,by decide⟩) (atomRight ⟨9465,by decide⟩) := by
  have hs : atomSpan ⟨9465,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9465,by decide⟩ = (⟨227592761,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9465,by decide⟩ = (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9465_0_0j0
  · exact n9465_0_0j1
  · exact n9465_0_0j2
  · exact n9465_0_0j3
  · exact n9465_0_0j4
  · exact n9465_0_0j5
  · exact n9465_0_0j6
  · exact n9465_0_0j7
  · exact n9465_0_0j8
  · exact n9465_0_0j9
  · exact n9465_0_0j10
private theorem n9466_0_0j0 : SpanFeatureComponent (atomOwner ⟨9466,by decide⟩) 135 (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9466_0_0v (by simp) n9466_0_0t0
private theorem n9466_0_0j1 : SpanFeatureComponent (atomOwner ⟨9466,by decide⟩) 135 (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9466_0_0v (by simp) n9466_0_0t1
private theorem n9466_0_0j2 : SpanFeatureComponent (atomOwner ⟨9466,by decide⟩) 135 (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9466_0_0v (by simp) n9466_0_0t2
private theorem n9466_0_0j3 : SpanFeatureComponent (atomOwner ⟨9466,by decide⟩) 135 (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9466_0_0v (by simp) n9466_0_0t3
private theorem n9466_0_0j5 : SpanFeatureComponent (atomOwner ⟨9466,by decide⟩) 135 (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9466_0_0v (by simp) n9466_0_0t5
private theorem n9466_0_0j6 : SpanFeatureComponent (atomOwner ⟨9466,by decide⟩) 135 (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9466_0_0v (fun _ => activeSpan135) n9466_0_0t6
private theorem n9466_0_0j7 : SpanFeatureComponent (atomOwner ⟨9466,by decide⟩) 135 (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9466_0_0v (by simp) n9466_0_0t7
private theorem n9466_0_0j8 : SpanFeatureComponent (atomOwner ⟨9466,by decide⟩) 135 (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9466_0_0v (by simp) n9466_0_0t8
private theorem n9466_0_0j9 : SpanFeatureComponent (atomOwner ⟨9466,by decide⟩) 135 (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9466_0_0v (by simp) n9466_0_0t9
private theorem n9466_0_0j4 : SpanFeatureComponent (atomOwner ⟨9466,by decide⟩) 135 (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9466_valid endpointValue9467_valid endpointPass9466_4
private theorem n9466_0_0j10 : SpanFeatureComponent (atomOwner ⟨9466,by decide⟩) 135 (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9466_valid endpointValue9467_valid endpointPass9466_10
theorem atomReplay9466 : Numerics.SpanFeatureBounds (atomOwner ⟨9466,by decide⟩) (atomSpan ⟨9466,by decide⟩) (atomLeft ⟨9466,by decide⟩) (atomRight ⟨9466,by decide⟩) := by
  have hs : atomSpan ⟨9466,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9466,by decide⟩ = (⟨3840680647,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9466,by decide⟩ = (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9466_0_0j0
  · exact n9466_0_0j1
  · exact n9466_0_0j2
  · exact n9466_0_0j3
  · exact n9466_0_0j4
  · exact n9466_0_0j5
  · exact n9466_0_0j6
  · exact n9466_0_0j7
  · exact n9466_0_0j8
  · exact n9466_0_0j9
  · exact n9466_0_0j10
private theorem n9467_0_0j0 : SpanFeatureComponent (atomOwner ⟨9467,by decide⟩) 135 (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) (⟨17781417,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9467_0_0v (by simp) n9467_0_0t0
private theorem n9467_0_0j1 : SpanFeatureComponent (atomOwner ⟨9467,by decide⟩) 135 (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) (⟨17781417,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9467_0_0v (by simp) n9467_0_0t1
private theorem n9467_0_0j2 : SpanFeatureComponent (atomOwner ⟨9467,by decide⟩) 135 (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) (⟨17781417,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9467_0_0v (by simp) n9467_0_0t2
private theorem n9467_0_0j3 : SpanFeatureComponent (atomOwner ⟨9467,by decide⟩) 135 (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) (⟨17781417,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9467_0_0v (by simp) n9467_0_0t3
private theorem n9467_0_0j5 : SpanFeatureComponent (atomOwner ⟨9467,by decide⟩) 135 (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) (⟨17781417,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9467_0_0v (by simp) n9467_0_0t5
private theorem n9467_0_0j6 : SpanFeatureComponent (atomOwner ⟨9467,by decide⟩) 135 (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) (⟨17781417,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9467_0_0v (fun _ => activeSpan135) n9467_0_0t6
private theorem n9467_0_0j7 : SpanFeatureComponent (atomOwner ⟨9467,by decide⟩) 135 (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) (⟨17781417,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9467_0_0v (by simp) n9467_0_0t7
private theorem n9467_0_0j8 : SpanFeatureComponent (atomOwner ⟨9467,by decide⟩) 135 (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) (⟨17781417,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9467_0_0v (by simp) n9467_0_0t8
private theorem n9467_0_0j9 : SpanFeatureComponent (atomOwner ⟨9467,by decide⟩) 135 (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) (⟨17781417,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9467_0_0v (by simp) n9467_0_0t9
private theorem n9467_0_0j4 : SpanFeatureComponent (atomOwner ⟨9467,by decide⟩) 135 (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) (⟨17781417,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9467_valid endpointValue9468_valid endpointPass9467_4
private theorem n9467_0_0j10 : SpanFeatureComponent (atomOwner ⟨9467,by decide⟩) 135 (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) (⟨17781417,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9467_valid endpointValue9468_valid endpointPass9467_10
theorem atomReplay9467 : Numerics.SpanFeatureBounds (atomOwner ⟨9467,by decide⟩) (atomSpan ⟨9467,by decide⟩) (atomLeft ⟨9467,by decide⟩) (atomRight ⟨9467,by decide⟩) := by
  have hs : atomSpan ⟨9467,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9467,by decide⟩ = (⟨1229034685,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9467,by decide⟩ = (⟨17781417,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9467_0_0j0
  · exact n9467_0_0j1
  · exact n9467_0_0j2
  · exact n9467_0_0j3
  · exact n9467_0_0j4
  · exact n9467_0_0j5
  · exact n9467_0_0j6
  · exact n9467_0_0j7
  · exact n9467_0_0j8
  · exact n9467_0_0j9
  · exact n9467_0_0j10
private theorem n9468_0_0j0 : SpanFeatureComponent (atomOwner ⟨9468,by decide⟩) 135 (⟨17781417,26214400,by decide,by decide⟩ : ℚ) (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9468_0_0v (by simp) n9468_0_0t0
private theorem n9468_0_0j1 : SpanFeatureComponent (atomOwner ⟨9468,by decide⟩) 135 (⟨17781417,26214400,by decide,by decide⟩ : ℚ) (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9468_0_0v (by simp) n9468_0_0t1
private theorem n9468_0_0j2 : SpanFeatureComponent (atomOwner ⟨9468,by decide⟩) 135 (⟨17781417,26214400,by decide,by decide⟩ : ℚ) (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9468_0_0v (by simp) n9468_0_0t2
private theorem n9468_0_0j3 : SpanFeatureComponent (atomOwner ⟨9468,by decide⟩) 135 (⟨17781417,26214400,by decide,by decide⟩ : ℚ) (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9468_0_0v (by simp) n9468_0_0t3
private theorem n9468_0_0j5 : SpanFeatureComponent (atomOwner ⟨9468,by decide⟩) 135 (⟨17781417,26214400,by decide,by decide⟩ : ℚ) (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9468_0_0v (by simp) n9468_0_0t5
private theorem n9468_0_0j6 : SpanFeatureComponent (atomOwner ⟨9468,by decide⟩) 135 (⟨17781417,26214400,by decide,by decide⟩ : ℚ) (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9468_0_0v (fun _ => activeSpan135) n9468_0_0t6
private theorem n9468_0_0j7 : SpanFeatureComponent (atomOwner ⟨9468,by decide⟩) 135 (⟨17781417,26214400,by decide,by decide⟩ : ℚ) (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9468_0_0v (by simp) n9468_0_0t7
private theorem n9468_0_0j8 : SpanFeatureComponent (atomOwner ⟨9468,by decide⟩) 135 (⟨17781417,26214400,by decide,by decide⟩ : ℚ) (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9468_0_0v (by simp) n9468_0_0t8
private theorem n9468_0_0j9 : SpanFeatureComponent (atomOwner ⟨9468,by decide⟩) 135 (⟨17781417,26214400,by decide,by decide⟩ : ℚ) (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9468_0_0v (by simp) n9468_0_0t9
private theorem n9468_0_0j4 : SpanFeatureComponent (atomOwner ⟨9468,by decide⟩) 135 (⟨17781417,26214400,by decide,by decide⟩ : ℚ) (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9468_valid endpointValue9469_valid endpointPass9468_4
private theorem n9468_0_0j10 : SpanFeatureComponent (atomOwner ⟨9468,by decide⟩) 135 (⟨17781417,26214400,by decide,by decide⟩ : ℚ) (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9468_valid endpointValue9469_valid endpointPass9468_10
theorem atomReplay9468 : Numerics.SpanFeatureBounds (atomOwner ⟨9468,by decide⟩) (atomSpan ⟨9468,by decide⟩) (atomLeft ⟨9468,by decide⟩) (atomRight ⟨9468,by decide⟩) := by
  have hs : atomSpan ⟨9468,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9468,by decide⟩ = (⟨17781417,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9468,by decide⟩ = (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9468_0_0j0
  · exact n9468_0_0j1
  · exact n9468_0_0j2
  · exact n9468_0_0j3
  · exact n9468_0_0j4
  · exact n9468_0_0j5
  · exact n9468_0_0j6
  · exact n9468_0_0j7
  · exact n9468_0_0j8
  · exact n9468_0_0j9
  · exact n9468_0_0j10
private theorem n9469_0_0j0 : SpanFeatureComponent (atomOwner ⟨9469,by decide⟩) 135 (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9469_0_0v (by simp) n9469_0_0t0
private theorem n9469_0_0j1 : SpanFeatureComponent (atomOwner ⟨9469,by decide⟩) 135 (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9469_0_0v (by simp) n9469_0_0t1
private theorem n9469_0_0j2 : SpanFeatureComponent (atomOwner ⟨9469,by decide⟩) 135 (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9469_0_0v (by simp) n9469_0_0t2
private theorem n9469_0_0j3 : SpanFeatureComponent (atomOwner ⟨9469,by decide⟩) 135 (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9469_0_0v (by simp) n9469_0_0t3
private theorem n9469_0_0j5 : SpanFeatureComponent (atomOwner ⟨9469,by decide⟩) 135 (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9469_0_0v (by simp) n9469_0_0t5
private theorem n9469_0_0j6 : SpanFeatureComponent (atomOwner ⟨9469,by decide⟩) 135 (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9469_0_0v (fun _ => activeSpan135) n9469_0_0t6
private theorem n9469_0_0j7 : SpanFeatureComponent (atomOwner ⟨9469,by decide⟩) 135 (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9469_0_0v (by simp) n9469_0_0t7
private theorem n9469_0_0j8 : SpanFeatureComponent (atomOwner ⟨9469,by decide⟩) 135 (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9469_0_0v (by simp) n9469_0_0t8
private theorem n9469_0_0j9 : SpanFeatureComponent (atomOwner ⟨9469,by decide⟩) 135 (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9469_0_0v (by simp) n9469_0_0t9
private theorem n9469_0_0j4 : SpanFeatureComponent (atomOwner ⟨9469,by decide⟩) 135 (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9469_valid endpointValue9470_valid endpointPass9469_4
private theorem n9469_0_0j10 : SpanFeatureComponent (atomOwner ⟨9469,by decide⟩) 135 (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9469_valid endpointValue9470_valid endpointPass9469_10
theorem atomReplay9469 : Numerics.SpanFeatureBounds (atomOwner ⟨9469,by decide⟩) (atomSpan ⟨9469,by decide⟩) (atomLeft ⟨9469,by decide⟩) (atomRight ⟨9469,by decide⟩) := by
  have hs : atomSpan ⟨9469,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9469,by decide⟩ = (⟨30726709523,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9469,by decide⟩ = (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9469_0_0j0
  · exact n9469_0_0j1
  · exact n9469_0_0j2
  · exact n9469_0_0j3
  · exact n9469_0_0j4
  · exact n9469_0_0j5
  · exact n9469_0_0j6
  · exact n9469_0_0j7
  · exact n9469_0_0j8
  · exact n9469_0_0j9
  · exact n9469_0_0j10
private theorem n9470_0_0j0 : SpanFeatureComponent (atomOwner ⟨9470,by decide⟩) 135 (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9470_0_0v (by simp) n9470_0_0t0
private theorem n9470_0_0j1 : SpanFeatureComponent (atomOwner ⟨9470,by decide⟩) 135 (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9470_0_0v (by simp) n9470_0_0t1
private theorem n9470_0_0j2 : SpanFeatureComponent (atomOwner ⟨9470,by decide⟩) 135 (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9470_0_0v (by simp) n9470_0_0t2
private theorem n9470_0_0j3 : SpanFeatureComponent (atomOwner ⟨9470,by decide⟩) 135 (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9470_0_0v (by simp) n9470_0_0t3
private theorem n9470_0_0j5 : SpanFeatureComponent (atomOwner ⟨9470,by decide⟩) 135 (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9470_0_0v (by simp) n9470_0_0t5
private theorem n9470_0_0j6 : SpanFeatureComponent (atomOwner ⟨9470,by decide⟩) 135 (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9470_0_0v (fun _ => activeSpan135) n9470_0_0t6
private theorem n9470_0_0j7 : SpanFeatureComponent (atomOwner ⟨9470,by decide⟩) 135 (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9470_0_0v (by simp) n9470_0_0t7
private theorem n9470_0_0j8 : SpanFeatureComponent (atomOwner ⟨9470,by decide⟩) 135 (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9470_0_0v (by simp) n9470_0_0t8
private theorem n9470_0_0j9 : SpanFeatureComponent (atomOwner ⟨9470,by decide⟩) 135 (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9470_0_0v (by simp) n9470_0_0t9
private theorem n9470_0_0j4 : SpanFeatureComponent (atomOwner ⟨9470,by decide⟩) 135 (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9470_valid endpointValue9471_valid endpointPass9470_4
private theorem n9470_0_0j10 : SpanFeatureComponent (atomOwner ⟨9470,by decide⟩) 135 (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9470_valid endpointValue9471_valid endpointPass9470_10
theorem atomReplay9470 : Numerics.SpanFeatureBounds (atomOwner ⟨9470,by decide⟩) (atomSpan ⟨9470,by decide⟩) (atomLeft ⟨9470,by decide⟩) (atomRight ⟨9470,by decide⟩) := by
  have hs : atomSpan ⟨9470,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9470,by decide⟩ = (⟨768178249,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9470,by decide⟩ = (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9470_0_0j0
  · exact n9470_0_0j1
  · exact n9470_0_0j2
  · exact n9470_0_0j3
  · exact n9470_0_0j4
  · exact n9470_0_0j5
  · exact n9470_0_0j6
  · exact n9470_0_0j7
  · exact n9470_0_0j8
  · exact n9470_0_0j9
  · exact n9470_0_0j10
private theorem n9471_0_0j0 : SpanFeatureComponent (atomOwner ⟨9471,by decide⟩) 135 (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) (⟨12003113,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9471_0_0v (by simp) n9471_0_0t0
private theorem n9471_0_0j1 : SpanFeatureComponent (atomOwner ⟨9471,by decide⟩) 135 (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) (⟨12003113,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9471_0_0v (by simp) n9471_0_0t1
private theorem n9471_0_0j2 : SpanFeatureComponent (atomOwner ⟨9471,by decide⟩) 135 (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) (⟨12003113,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9471_0_0v (by simp) n9471_0_0t2
private theorem n9471_0_0j3 : SpanFeatureComponent (atomOwner ⟨9471,by decide⟩) 135 (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) (⟨12003113,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9471_0_0v (by simp) n9471_0_0t3
private theorem n9471_0_0j5 : SpanFeatureComponent (atomOwner ⟨9471,by decide⟩) 135 (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) (⟨12003113,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9471_0_0v (by simp) n9471_0_0t5
private theorem n9471_0_0j6 : SpanFeatureComponent (atomOwner ⟨9471,by decide⟩) 135 (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) (⟨12003113,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9471_0_0v (fun _ => activeSpan135) n9471_0_0t6
private theorem n9471_0_0j7 : SpanFeatureComponent (atomOwner ⟨9471,by decide⟩) 135 (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) (⟨12003113,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9471_0_0v (by simp) n9471_0_0t7
private theorem n9471_0_0j8 : SpanFeatureComponent (atomOwner ⟨9471,by decide⟩) 135 (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) (⟨12003113,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9471_0_0v (by simp) n9471_0_0t8
private theorem n9471_0_0j9 : SpanFeatureComponent (atomOwner ⟨9471,by decide⟩) 135 (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) (⟨12003113,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9471_0_0v (by simp) n9471_0_0t9
private theorem n9471_0_0j4 : SpanFeatureComponent (atomOwner ⟨9471,by decide⟩) 135 (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) (⟨12003113,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9471_valid endpointValue9472_valid endpointPass9471_4
private theorem n9471_0_0j10 : SpanFeatureComponent (atomOwner ⟨9471,by decide⟩) 135 (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) (⟨12003113,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9471_valid endpointValue9472_valid endpointPass9471_10
theorem atomReplay9471 : Numerics.SpanFeatureBounds (atomOwner ⟨9471,by decide⟩) (atomSpan ⟨9471,by decide⟩) (atomLeft ⟨9471,by decide⟩) (atomRight ⟨9471,by decide⟩) := by
  have hs : atomSpan ⟨9471,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9471,by decide⟩ = (⟨1138057403,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9471,by decide⟩ = (⟨12003113,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9471_0_0j0
  · exact n9471_0_0j1
  · exact n9471_0_0j2
  · exact n9471_0_0j3
  · exact n9471_0_0j4
  · exact n9471_0_0j5
  · exact n9471_0_0j6
  · exact n9471_0_0j7
  · exact n9471_0_0j8
  · exact n9471_0_0j9
  · exact n9471_0_0j10

theorem replayPart295 : CoversIndices AtomReplayed 9440 9472 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9440 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9440
  · intro h
    exact atomReplay9441
  · intro h
    exact atomReplay9442
  · intro h
    exact atomReplay9443
  · intro h
    exact atomReplay9444
  · intro h
    exact atomReplay9445
  · intro h
    exact atomReplay9446
  · intro h
    exact atomReplay9447
  · intro h
    exact atomReplay9448
  · intro h
    exact atomReplay9449
  · intro h
    exact atomReplay9450
  · intro h
    exact atomReplay9451
  · intro h
    exact atomReplay9452
  · intro h
    exact atomReplay9453
  · intro h
    exact atomReplay9454
  · intro h
    exact atomReplay9455
  · intro h
    exact atomReplay9456
  · intro h
    exact atomReplay9457
  · intro h
    exact atomReplay9458
  · intro h
    exact atomReplay9459
  · intro h
    exact atomReplay9460
  · intro h
    exact atomReplay9461
  · intro h
    exact atomReplay9462
  · intro h
    exact atomReplay9463
  · intro h
    exact atomReplay9464
  · intro h
    exact atomReplay9465
  · intro h
    exact atomReplay9466
  · intro h
    exact atomReplay9467
  · intro h
    exact atomReplay9468
  · intro h
    exact atomReplay9469
  · intro h
    exact atomReplay9470
  · intro h
    exact atomReplay9471
end Frankl.CertificateFeature
