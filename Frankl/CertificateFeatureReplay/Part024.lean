import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part024
import Frankl.CertificateFeatureReplay.Part022
import Frankl.CertificateActiveSets.Part009
import Frankl.CertificateActiveSets.Part010
import Frankl.CertificateActiveSets.Part011
import Frankl.CertificateActiveSets.Part012
import Frankl.CertificateActiveSets.Part013
import Frankl.CertificateActiveSets.Part014
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part005
import Frankl.CertificateDerivativeRegions.Part006
import Frankl.CertificateDerivativeRegions.Part007
import Frankl.CertificateDerivativeRegions.Part008
import Frankl.CertificateDerivativeRegions.Part033
import Frankl.CertificateDerivativeRegions.Part034
import Frankl.CertificateDerivativeRegions.Part035
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n768_0_0j0 : SpanFeatureComponent (atomOwner ⟨768,by decide⟩) 38 (⟨523,2700,by decide,by decide⟩ : ℚ) (⟨39,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n768_0_0v (by simp) n768_0_0t0
private theorem n768_0_0j1 : SpanFeatureComponent (atomOwner ⟨768,by decide⟩) 38 (⟨523,2700,by decide,by decide⟩ : ℚ) (⟨39,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n768_0_0v (by simp) n768_0_0t1
private theorem n768_0_0j2 : SpanFeatureComponent (atomOwner ⟨768,by decide⟩) 38 (⟨523,2700,by decide,by decide⟩ : ℚ) (⟨39,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n768_0_0v (by simp) n768_0_0t2
private theorem n768_0_0j3 : SpanFeatureComponent (atomOwner ⟨768,by decide⟩) 38 (⟨523,2700,by decide,by decide⟩ : ℚ) (⟨39,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n768_0_0v (by simp) n768_0_0t3
private theorem n768_0_0j5 : SpanFeatureComponent (atomOwner ⟨768,by decide⟩) 38 (⟨523,2700,by decide,by decide⟩ : ℚ) (⟨39,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n768_0_0v (by simp) n768_0_0t5
private theorem n768_0_0j6 : SpanFeatureComponent (atomOwner ⟨768,by decide⟩) 38 (⟨523,2700,by decide,by decide⟩ : ℚ) (⟨39,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes38) n768_0_0v (fun _ => activeSpan38) n768_0_0t6
private theorem n768_0_0j7 : SpanFeatureComponent (atomOwner ⟨768,by decide⟩) 38 (⟨523,2700,by decide,by decide⟩ : ℚ) (⟨39,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n768_0_0v (by simp) n768_0_0t7
private theorem n768_0_0j8 : SpanFeatureComponent (atomOwner ⟨768,by decide⟩) 38 (⟨523,2700,by decide,by decide⟩ : ℚ) (⟨39,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n768_0_0v (by simp) n768_0_0t8
private theorem n768_0_0j9 : SpanFeatureComponent (atomOwner ⟨768,by decide⟩) 38 (⟨523,2700,by decide,by decide⟩ : ℚ) (⟨39,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n768_0_0v (by simp) n768_0_0t9
private theorem n768_0_0j4 : SpanFeatureComponent (atomOwner ⟨768,by decide⟩) 38 (⟨523,2700,by decide,by decide⟩ : ℚ) (⟨39,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion45.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue768_valid endpointValue769_valid endpointPass768_4
private theorem n768_0_0j10 : SpanFeatureComponent (atomOwner ⟨768,by decide⟩) 38 (⟨523,2700,by decide,by decide⟩ : ℚ) (⟨39,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion266.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue768_valid endpointValue769_valid endpointPass768_10
theorem atomReplay768 : Numerics.SpanFeatureBounds (atomOwner ⟨768,by decide⟩) (atomSpan ⟨768,by decide⟩) (atomLeft ⟨768,by decide⟩) (atomRight ⟨768,by decide⟩) := by
  have hs : atomSpan ⟨768,by decide⟩ = 38 := by decide +kernel
  have hl : atomLeft ⟨768,by decide⟩ = (⟨523,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨768,by decide⟩ = (⟨39,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n768_0_0j0
  · exact n768_0_0j1
  · exact n768_0_0j2
  · exact n768_0_0j3
  · exact n768_0_0j4
  · exact n768_0_0j5
  · exact n768_0_0j6
  · exact n768_0_0j7
  · exact n768_0_0j8
  · exact n768_0_0j9
  · exact n768_0_0j10
private theorem n769_0_0j0 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨39,200,by decide,by decide⟩ : ℚ) (⟨53,270,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n769_0_0v (by simp) n769_0_0t0
private theorem n769_0_0j1 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨39,200,by decide,by decide⟩ : ℚ) (⟨53,270,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n769_0_0v (by simp) n769_0_0t1
private theorem n769_0_0j2 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨39,200,by decide,by decide⟩ : ℚ) (⟨53,270,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n769_0_0v (by simp) n769_0_0t2
private theorem n769_0_0j3 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨39,200,by decide,by decide⟩ : ℚ) (⟨53,270,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n769_0_0v (by simp) n769_0_0t3
private theorem n769_0_0j6 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨39,200,by decide,by decide⟩ : ℚ) (⟨53,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes39) n769_0_0v (fun _ => activeSpan39) n769_0_0t6
private theorem n769_0_0j7 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨39,200,by decide,by decide⟩ : ℚ) (⟨53,270,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n769_0_0v (by simp) n769_0_0t7
private theorem n769_0_0j8 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨39,200,by decide,by decide⟩ : ℚ) (⟨53,270,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n769_0_0v (by simp) n769_0_0t8
private theorem n769_0_0j9 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨39,200,by decide,by decide⟩ : ℚ) (⟨53,270,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n769_0_0v (by simp) n769_0_0t9
private theorem n769_1_0j5 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨39,200,by decide,by decide⟩ : ℚ) (⟨211,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n769_1_0v (by simp) n769_1_0t5
private theorem n769_2_2j5 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨211,1080,by decide,by decide⟩ : ℚ) (⟨1253,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n769_2_2v (by simp) n769_2_2t5
private theorem n769_2_3j5 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨1253,6400,by decide,by decide⟩ : ℚ) (⟨53,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n769_2_3v (by simp) n769_2_3t5
private theorem n769_1_1j5 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨211,1080,by decide,by decide⟩ : ℚ) (⟨53,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n769_2_2j5 n769_2_3j5
private theorem n769_0_0j5 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨39,200,by decide,by decide⟩ : ℚ) (⟨53,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n769_1_0j5 n769_1_1j5
private theorem n769_0_0j4 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨39,200,by decide,by decide⟩ : ℚ) (⟨53,270,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion46.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue769_valid endpointValue770_valid endpointPass769_4
private theorem n769_0_0j10 : SpanFeatureComponent (atomOwner ⟨769,by decide⟩) 39 (⟨39,200,by decide,by decide⟩ : ℚ) (⟨53,270,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion267.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue769_valid endpointValue770_valid endpointPass769_10
theorem atomReplay769 : Numerics.SpanFeatureBounds (atomOwner ⟨769,by decide⟩) (atomSpan ⟨769,by decide⟩) (atomLeft ⟨769,by decide⟩) (atomRight ⟨769,by decide⟩) := by
  have hs : atomSpan ⟨769,by decide⟩ = 39 := by decide +kernel
  have hl : atomLeft ⟨769,by decide⟩ = (⟨39,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨769,by decide⟩ = (⟨53,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n769_0_0j0
  · exact n769_0_0j1
  · exact n769_0_0j2
  · exact n769_0_0j3
  · exact n769_0_0j4
  · exact n769_0_0j5
  · exact n769_0_0j6
  · exact n769_0_0j7
  · exact n769_0_0j8
  · exact n769_0_0j9
  · exact n769_0_0j10
private theorem n770_0_0j0 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n770_0_0v (by simp) n770_0_0t0
private theorem n770_0_0j1 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n770_0_0v (by simp) n770_0_0t1
private theorem n770_0_0j2 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n770_0_0v (by simp) n770_0_0t2
private theorem n770_0_0j3 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n770_0_0v (by simp) n770_0_0t3
private theorem n770_0_0j7 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n770_0_0v (by simp) n770_0_0t7
private theorem n770_0_0j8 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n770_0_0v (by simp) n770_0_0t8
private theorem n770_0_0j9 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n770_0_0v (by simp) n770_0_0t9
private theorem n770_2_0j5 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨79,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n770_2_0v (by simp) n770_2_0t5
private theorem n770_2_0j6 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨79,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes39) n770_2_0v (fun _ => activeSpan39) n770_2_0t6
private theorem n770_2_1j5 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨79,400,by decide,by decide⟩ : ℚ) (⟨1073,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n770_2_1v (by simp) n770_2_1t5
private theorem n770_2_1j6 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨79,400,by decide,by decide⟩ : ℚ) (⟨1073,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes39) n770_2_1v (fun _ => activeSpan39) n770_2_1t6
private theorem n770_1_0j5 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨1073,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n770_2_0j5 n770_2_1j5
private theorem n770_1_0j6 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨1073,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n770_2_0j6 n770_2_1j6
private theorem n770_2_2j6 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨1073,5400,by decide,by decide⟩ : ℚ) (⟨539,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes39) n770_2_2v (fun _ => activeSpan39) n770_2_2t6
private theorem n770_3_4j5 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨1073,5400,by decide,by decide⟩ : ℚ) (⟨51,256,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n770_3_4v (by simp) n770_3_4t5
private theorem n770_3_5j5 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨51,256,by decide,by decide⟩ : ℚ) (⟨539,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n770_3_5v (by simp) n770_3_5t5
private theorem n770_2_2j5 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨1073,5400,by decide,by decide⟩ : ℚ) (⟨539,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n770_3_4j5 n770_3_5j5
private theorem n770_2_3j5 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨539,2700,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n770_2_3v (by simp) n770_2_3t5
private theorem n770_2_3j6 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨539,2700,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes39) n770_2_3v (fun _ => activeSpan39) n770_2_3t6
private theorem n770_1_1j5 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨1073,5400,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n770_2_2j5 n770_2_3j5
private theorem n770_1_1j6 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨1073,5400,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n770_2_2j6 n770_2_3j6
private theorem n770_0_0j5 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n770_1_0j5 n770_1_1j5
private theorem n770_0_0j6 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n770_1_0j6 n770_1_1j6
private theorem n770_0_0j4 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion46.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue770_valid endpointValue771_valid endpointPass770_4
private theorem n770_0_0j10 : SpanFeatureComponent (atomOwner ⟨770,by decide⟩) 39 (⟨53,270,by decide,by decide⟩ : ℚ) (⟨1,5,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion267.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue770_valid endpointValue771_valid endpointPass770_10
theorem atomReplay770 : Numerics.SpanFeatureBounds (atomOwner ⟨770,by decide⟩) (atomSpan ⟨770,by decide⟩) (atomLeft ⟨770,by decide⟩) (atomRight ⟨770,by decide⟩) := by
  have hs : atomSpan ⟨770,by decide⟩ = 39 := by decide +kernel
  have hl : atomLeft ⟨770,by decide⟩ = (⟨53,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨770,by decide⟩ = (⟨1,5,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n770_0_0j0
  · exact n770_0_0j1
  · exact n770_0_0j2
  · exact n770_0_0j3
  · exact n770_0_0j4
  · exact n770_0_0j5
  · exact n770_0_0j6
  · exact n770_0_0j7
  · exact n770_0_0j8
  · exact n770_0_0j9
  · exact n770_0_0j10
private theorem n771_0_0j0 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨11,54,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n771_0_0v (by simp) n771_0_0t0
private theorem n771_0_0j1 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨11,54,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n771_0_0v (by simp) n771_0_0t1
private theorem n771_0_0j2 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨11,54,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n771_0_0v (by simp) n771_0_0t2
private theorem n771_0_0j3 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨11,54,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n771_0_0v (by simp) n771_0_0t3
private theorem n771_0_0j7 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨11,54,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n771_0_0v (by simp) n771_0_0t7
private theorem n771_0_0j8 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨11,54,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n771_0_0v (by simp) n771_0_0t8
private theorem n771_0_0j9 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨11,54,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n771_0_0v (by simp) n771_0_0t9
private theorem n771_2_0j5 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨541,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n771_2_0v (by simp) n771_2_0t5
private theorem n771_2_0j6 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨541,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes40) n771_2_0v (fun _ => activeSpan40) n771_2_0t6
private theorem n771_2_1j5 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨541,2700,by decide,by decide⟩ : ℚ) (⟨1087,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n771_2_1v (by simp) n771_2_1t5
private theorem n771_2_1j6 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨541,2700,by decide,by decide⟩ : ℚ) (⟨1087,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes40) n771_2_1v (fun _ => activeSpan40) n771_2_1t6
private theorem n771_1_0j5 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨1087,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n771_2_0j5 n771_2_1j5
private theorem n771_1_0j6 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨1087,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n771_2_0j6 n771_2_1j6
private theorem n771_1_1j5 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1087,5400,by decide,by decide⟩ : ℚ) (⟨11,54,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n771_1_1v (by simp) n771_1_1t5
private theorem n771_1_1j6 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1087,5400,by decide,by decide⟩ : ℚ) (⟨11,54,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes40) n771_1_1v (fun _ => activeSpan40) n771_1_1t6
private theorem n771_0_0j5 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨11,54,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n771_1_0j5 n771_1_1j5
private theorem n771_0_0j6 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨11,54,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n771_1_0j6 n771_1_1j6
private theorem n771_0_0j4 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨11,54,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion47.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue771_valid endpointValue772_valid endpointPass771_4
private theorem n771_0_0j10 : SpanFeatureComponent (atomOwner ⟨771,by decide⟩) 40 (⟨1,5,by decide,by decide⟩ : ℚ) (⟨11,54,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion268.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue771_valid endpointValue772_valid endpointPass771_10
theorem atomReplay771 : Numerics.SpanFeatureBounds (atomOwner ⟨771,by decide⟩) (atomSpan ⟨771,by decide⟩) (atomLeft ⟨771,by decide⟩) (atomRight ⟨771,by decide⟩) := by
  have hs : atomSpan ⟨771,by decide⟩ = 40 := by decide +kernel
  have hl : atomLeft ⟨771,by decide⟩ = (⟨1,5,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨771,by decide⟩ = (⟨11,54,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n771_0_0j0
  · exact n771_0_0j1
  · exact n771_0_0j2
  · exact n771_0_0j3
  · exact n771_0_0j4
  · exact n771_0_0j5
  · exact n771_0_0j6
  · exact n771_0_0j7
  · exact n771_0_0j8
  · exact n771_0_0j9
  · exact n771_0_0j10
private theorem n772_0_0j0 : SpanFeatureComponent (atomOwner ⟨772,by decide⟩) 40 (⟨11,54,by decide,by decide⟩ : ℚ) (⟨41,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n772_0_0v (by simp) n772_0_0t0
private theorem n772_0_0j1 : SpanFeatureComponent (atomOwner ⟨772,by decide⟩) 40 (⟨11,54,by decide,by decide⟩ : ℚ) (⟨41,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n772_0_0v (by simp) n772_0_0t1
private theorem n772_0_0j2 : SpanFeatureComponent (atomOwner ⟨772,by decide⟩) 40 (⟨11,54,by decide,by decide⟩ : ℚ) (⟨41,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n772_0_0v (by simp) n772_0_0t2
private theorem n772_0_0j3 : SpanFeatureComponent (atomOwner ⟨772,by decide⟩) 40 (⟨11,54,by decide,by decide⟩ : ℚ) (⟨41,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n772_0_0v (by simp) n772_0_0t3
private theorem n772_0_0j6 : SpanFeatureComponent (atomOwner ⟨772,by decide⟩) 40 (⟨11,54,by decide,by decide⟩ : ℚ) (⟨41,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes40) n772_0_0v (fun _ => activeSpan40) n772_0_0t6
private theorem n772_0_0j7 : SpanFeatureComponent (atomOwner ⟨772,by decide⟩) 40 (⟨11,54,by decide,by decide⟩ : ℚ) (⟨41,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n772_0_0v (by simp) n772_0_0t7
private theorem n772_0_0j8 : SpanFeatureComponent (atomOwner ⟨772,by decide⟩) 40 (⟨11,54,by decide,by decide⟩ : ℚ) (⟨41,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n772_0_0v (by simp) n772_0_0t8
private theorem n772_0_0j9 : SpanFeatureComponent (atomOwner ⟨772,by decide⟩) 40 (⟨11,54,by decide,by decide⟩ : ℚ) (⟨41,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n772_0_0v (by simp) n772_0_0t9
private theorem n772_1_0j5 : SpanFeatureComponent (atomOwner ⟨772,by decide⟩) 40 (⟨11,54,by decide,by decide⟩ : ℚ) (⟨221,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n772_1_0v (by simp) n772_1_0t5
private theorem n772_1_1j5 : SpanFeatureComponent (atomOwner ⟨772,by decide⟩) 40 (⟨221,1080,by decide,by decide⟩ : ℚ) (⟨41,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n772_1_1v (by simp) n772_1_1t5
private theorem n772_0_0j5 : SpanFeatureComponent (atomOwner ⟨772,by decide⟩) 40 (⟨11,54,by decide,by decide⟩ : ℚ) (⟨41,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n772_1_0j5 n772_1_1j5
private theorem n772_0_0j4 : SpanFeatureComponent (atomOwner ⟨772,by decide⟩) 40 (⟨11,54,by decide,by decide⟩ : ℚ) (⟨41,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion47.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue772_valid endpointValue773_valid endpointPass772_4
private theorem n772_0_0j10 : SpanFeatureComponent (atomOwner ⟨772,by decide⟩) 40 (⟨11,54,by decide,by decide⟩ : ℚ) (⟨41,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion268.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue772_valid endpointValue773_valid endpointPass772_10
theorem atomReplay772 : Numerics.SpanFeatureBounds (atomOwner ⟨772,by decide⟩) (atomSpan ⟨772,by decide⟩) (atomLeft ⟨772,by decide⟩) (atomRight ⟨772,by decide⟩) := by
  have hs : atomSpan ⟨772,by decide⟩ = 40 := by decide +kernel
  have hl : atomLeft ⟨772,by decide⟩ = (⟨11,54,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨772,by decide⟩ = (⟨41,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n772_0_0j0
  · exact n772_0_0j1
  · exact n772_0_0j2
  · exact n772_0_0j3
  · exact n772_0_0j4
  · exact n772_0_0j5
  · exact n772_0_0j6
  · exact n772_0_0j7
  · exact n772_0_0j8
  · exact n772_0_0j9
  · exact n772_0_0j10
private theorem n773_0_0j0 : SpanFeatureComponent (atomOwner ⟨773,by decide⟩) 41 (⟨41,200,by decide,by decide⟩ : ℚ) (⟨557,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n773_0_0v (by simp) n773_0_0t0
private theorem n773_0_0j1 : SpanFeatureComponent (atomOwner ⟨773,by decide⟩) 41 (⟨41,200,by decide,by decide⟩ : ℚ) (⟨557,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n773_0_0v (by simp) n773_0_0t1
private theorem n773_0_0j2 : SpanFeatureComponent (atomOwner ⟨773,by decide⟩) 41 (⟨41,200,by decide,by decide⟩ : ℚ) (⟨557,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n773_0_0v (by simp) n773_0_0t2
private theorem n773_0_0j3 : SpanFeatureComponent (atomOwner ⟨773,by decide⟩) 41 (⟨41,200,by decide,by decide⟩ : ℚ) (⟨557,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n773_0_0v (by simp) n773_0_0t3
private theorem n773_0_0j5 : SpanFeatureComponent (atomOwner ⟨773,by decide⟩) 41 (⟨41,200,by decide,by decide⟩ : ℚ) (⟨557,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n773_0_0v (by simp) n773_0_0t5
private theorem n773_0_0j6 : SpanFeatureComponent (atomOwner ⟨773,by decide⟩) 41 (⟨41,200,by decide,by decide⟩ : ℚ) (⟨557,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes41) n773_0_0v (fun _ => activeSpan41) n773_0_0t6
private theorem n773_0_0j7 : SpanFeatureComponent (atomOwner ⟨773,by decide⟩) 41 (⟨41,200,by decide,by decide⟩ : ℚ) (⟨557,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n773_0_0v (by simp) n773_0_0t7
private theorem n773_0_0j8 : SpanFeatureComponent (atomOwner ⟨773,by decide⟩) 41 (⟨41,200,by decide,by decide⟩ : ℚ) (⟨557,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n773_0_0v (by simp) n773_0_0t8
private theorem n773_0_0j9 : SpanFeatureComponent (atomOwner ⟨773,by decide⟩) 41 (⟨41,200,by decide,by decide⟩ : ℚ) (⟨557,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n773_0_0v (by simp) n773_0_0t9
private theorem n773_0_0j4 : SpanFeatureComponent (atomOwner ⟨773,by decide⟩) 41 (⟨41,200,by decide,by decide⟩ : ℚ) (⟨557,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion48.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue773_valid endpointValue774_valid endpointPass773_4
private theorem n773_0_0j10 : SpanFeatureComponent (atomOwner ⟨773,by decide⟩) 41 (⟨41,200,by decide,by decide⟩ : ℚ) (⟨557,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion269.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue773_valid endpointValue774_valid endpointPass773_10
theorem atomReplay773 : Numerics.SpanFeatureBounds (atomOwner ⟨773,by decide⟩) (atomSpan ⟨773,by decide⟩) (atomLeft ⟨773,by decide⟩) (atomRight ⟨773,by decide⟩) := by
  have hs : atomSpan ⟨773,by decide⟩ = 41 := by decide +kernel
  have hl : atomLeft ⟨773,by decide⟩ = (⟨41,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨773,by decide⟩ = (⟨557,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n773_0_0j0
  · exact n773_0_0j1
  · exact n773_0_0j2
  · exact n773_0_0j3
  · exact n773_0_0j4
  · exact n773_0_0j5
  · exact n773_0_0j6
  · exact n773_0_0j7
  · exact n773_0_0j8
  · exact n773_0_0j9
  · exact n773_0_0j10
private theorem n774_0_0j0 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨21,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n774_0_0v (by simp) n774_0_0t0
private theorem n774_0_0j1 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨21,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n774_0_0v (by simp) n774_0_0t1
private theorem n774_0_0j2 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨21,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n774_0_0v (by simp) n774_0_0t2
private theorem n774_0_0j3 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨21,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n774_0_0v (by simp) n774_0_0t3
private theorem n774_0_0j7 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨21,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n774_0_0v (by simp) n774_0_0t7
private theorem n774_0_0j8 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨21,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n774_0_0v (by simp) n774_0_0t8
private theorem n774_0_0j9 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨21,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n774_0_0v (by simp) n774_0_0t9
private theorem n774_2_0j6 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨83,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes41) n774_2_0v (fun _ => activeSpan41) n774_2_0t6
private theorem n774_3_0j5 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨35749,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n774_3_0v (by simp) n774_3_0t5
private theorem n774_3_1j5 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨35749,172800,by decide,by decide⟩ : ℚ) (⟨83,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n774_3_1v (by simp) n774_3_1t5
private theorem n774_2_0j5 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨83,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n774_3_0j5 n774_3_1j5
private theorem n774_2_1j5 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨83,400,by decide,by decide⟩ : ℚ) (⟨1127,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n774_2_1v (by simp) n774_2_1t5
private theorem n774_2_1j6 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨83,400,by decide,by decide⟩ : ℚ) (⟨1127,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes41) n774_2_1v (fun _ => activeSpan41) n774_2_1t6
private theorem n774_1_0j5 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨1127,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n774_2_0j5 n774_2_1j5
private theorem n774_1_0j6 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨1127,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n774_2_0j6 n774_2_1j6
private theorem n774_1_1j5 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨1127,5400,by decide,by decide⟩ : ℚ) (⟨21,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n774_1_1v (by simp) n774_1_1t5
private theorem n774_2_2j6 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨1127,5400,by decide,by decide⟩ : ℚ) (⟨283,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes41) n774_2_2v (fun _ => activeSpan41) n774_2_2t6
private theorem n774_2_3j6 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨283,1350,by decide,by decide⟩ : ℚ) (⟨21,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes41) n774_2_3v (fun _ => activeSpan41) n774_2_3t6
private theorem n774_1_1j6 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨1127,5400,by decide,by decide⟩ : ℚ) (⟨21,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n774_2_2j6 n774_2_3j6
private theorem n774_0_0j5 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨21,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n774_1_0j5 n774_1_1j5
private theorem n774_0_0j6 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨21,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n774_1_0j6 n774_1_1j6
private theorem n774_0_0j4 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨21,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion48.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue774_valid endpointValue775_valid endpointPass774_4
private theorem n774_0_0j10 : SpanFeatureComponent (atomOwner ⟨774,by decide⟩) 41 (⟨557,2700,by decide,by decide⟩ : ℚ) (⟨21,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion269.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue774_valid endpointValue775_valid endpointPass774_10
theorem atomReplay774 : Numerics.SpanFeatureBounds (atomOwner ⟨774,by decide⟩) (atomSpan ⟨774,by decide⟩) (atomLeft ⟨774,by decide⟩) (atomRight ⟨774,by decide⟩) := by
  have hs : atomSpan ⟨774,by decide⟩ = 41 := by decide +kernel
  have hl : atomLeft ⟨774,by decide⟩ = (⟨557,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨774,by decide⟩ = (⟨21,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n774_0_0j0
  · exact n774_0_0j1
  · exact n774_0_0j2
  · exact n774_0_0j3
  · exact n774_0_0j4
  · exact n774_0_0j5
  · exact n774_0_0j6
  · exact n774_0_0j7
  · exact n774_0_0j8
  · exact n774_0_0j9
  · exact n774_0_0j10
private theorem n775_0_0j0 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨577,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n775_0_0v (by simp) n775_0_0t0
private theorem n775_0_0j1 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨577,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n775_0_0v (by simp) n775_0_0t1
private theorem n775_0_0j2 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨577,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n775_0_0v (by simp) n775_0_0t2
private theorem n775_0_0j3 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨577,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n775_0_0v (by simp) n775_0_0t3
private theorem n775_0_0j7 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨577,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n775_0_0v (by simp) n775_0_0t7
private theorem n775_0_0j8 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨577,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n775_0_0v (by simp) n775_0_0t8
private theorem n775_0_0j9 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨577,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n775_0_0v (by simp) n775_0_0t9
private theorem n775_2_0j6 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨142,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes42) n775_2_0v (fun _ => activeSpan42) n775_2_0t6
private theorem n775_3_0j5 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨7261,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n775_3_0v (by simp) n775_3_0t5
private theorem n775_3_1j5 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨7261,34560,by decide,by decide⟩ : ℚ) (⟨142,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n775_3_1v (by simp) n775_3_1t5
private theorem n775_2_0j5 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨142,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n775_3_0j5 n775_3_1j5
private theorem n775_2_1j5 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨142,675,by decide,by decide⟩ : ℚ) (⟨1141,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n775_2_1v (by simp) n775_2_1t5
private theorem n775_2_1j6 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨142,675,by decide,by decide⟩ : ℚ) (⟨1141,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes42) n775_2_1v (fun _ => activeSpan42) n775_2_1t6
private theorem n775_1_0j5 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨1141,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n775_2_0j5 n775_2_1j5
private theorem n775_1_0j6 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨1141,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n775_2_0j6 n775_2_1j6
private theorem n775_1_1j5 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨1141,5400,by decide,by decide⟩ : ℚ) (⟨577,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n775_1_1v (by simp) n775_1_1t5
private theorem n775_1_1j6 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨1141,5400,by decide,by decide⟩ : ℚ) (⟨577,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes42) n775_1_1v (fun _ => activeSpan42) n775_1_1t6
private theorem n775_0_0j5 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨577,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n775_1_0j5 n775_1_1j5
private theorem n775_0_0j6 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨577,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n775_1_0j6 n775_1_1j6
private theorem n775_0_0j4 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨577,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion49.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue775_valid endpointValue776_valid endpointPass775_4
private theorem n775_0_0j10 : SpanFeatureComponent (atomOwner ⟨775,by decide⟩) 42 (⟨21,100,by decide,by decide⟩ : ℚ) (⟨577,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion270.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue775_valid endpointValue776_valid endpointPass775_10
theorem atomReplay775 : Numerics.SpanFeatureBounds (atomOwner ⟨775,by decide⟩) (atomSpan ⟨775,by decide⟩) (atomLeft ⟨775,by decide⟩) (atomRight ⟨775,by decide⟩) := by
  have hs : atomSpan ⟨775,by decide⟩ = 42 := by decide +kernel
  have hl : atomLeft ⟨775,by decide⟩ = (⟨21,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨775,by decide⟩ = (⟨577,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n775_0_0j0
  · exact n775_0_0j1
  · exact n775_0_0j2
  · exact n775_0_0j3
  · exact n775_0_0j4
  · exact n775_0_0j5
  · exact n775_0_0j6
  · exact n775_0_0j7
  · exact n775_0_0j8
  · exact n775_0_0j9
  · exact n775_0_0j10
private theorem n776_0_0j0 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨577,2700,by decide,by decide⟩ : ℚ) (⟨43,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n776_0_0v (by simp) n776_0_0t0
private theorem n776_0_0j1 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨577,2700,by decide,by decide⟩ : ℚ) (⟨43,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n776_0_0v (by simp) n776_0_0t1
private theorem n776_0_0j2 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨577,2700,by decide,by decide⟩ : ℚ) (⟨43,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n776_0_0v (by simp) n776_0_0t2
private theorem n776_0_0j3 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨577,2700,by decide,by decide⟩ : ℚ) (⟨43,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n776_0_0v (by simp) n776_0_0t3
private theorem n776_0_0j6 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨577,2700,by decide,by decide⟩ : ℚ) (⟨43,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes42) n776_0_0v (fun _ => activeSpan42) n776_0_0t6
private theorem n776_0_0j7 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨577,2700,by decide,by decide⟩ : ℚ) (⟨43,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n776_0_0v (by simp) n776_0_0t7
private theorem n776_0_0j8 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨577,2700,by decide,by decide⟩ : ℚ) (⟨43,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n776_0_0v (by simp) n776_0_0t8
private theorem n776_0_0j9 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨577,2700,by decide,by decide⟩ : ℚ) (⟨43,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n776_0_0v (by simp) n776_0_0t9
private theorem n776_2_0j5 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨577,2700,by decide,by decide⟩ : ℚ) (⟨1371,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n776_2_0v (by simp) n776_2_0t5
private theorem n776_2_1j5 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨1371,6400,by decide,by decide⟩ : ℚ) (⟨1159,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n776_2_1v (by simp) n776_2_1t5
private theorem n776_1_0j5 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨577,2700,by decide,by decide⟩ : ℚ) (⟨1159,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n776_2_0j5 n776_2_1j5
private theorem n776_1_1j5 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨1159,5400,by decide,by decide⟩ : ℚ) (⟨43,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n776_1_1v (by simp) n776_1_1t5
private theorem n776_0_0j5 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨577,2700,by decide,by decide⟩ : ℚ) (⟨43,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n776_1_0j5 n776_1_1j5
private theorem n776_0_0j4 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨577,2700,by decide,by decide⟩ : ℚ) (⟨43,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion49.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue776_valid endpointValue777_valid endpointPass776_4
private theorem n776_0_0j10 : SpanFeatureComponent (atomOwner ⟨776,by decide⟩) 42 (⟨577,2700,by decide,by decide⟩ : ℚ) (⟨43,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion270.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue776_valid endpointValue777_valid endpointPass776_10
theorem atomReplay776 : Numerics.SpanFeatureBounds (atomOwner ⟨776,by decide⟩) (atomSpan ⟨776,by decide⟩) (atomLeft ⟨776,by decide⟩) (atomRight ⟨776,by decide⟩) := by
  have hs : atomSpan ⟨776,by decide⟩ = 42 := by decide +kernel
  have hl : atomLeft ⟨776,by decide⟩ = (⟨577,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨776,by decide⟩ = (⟨43,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n776_0_0j0
  · exact n776_0_0j1
  · exact n776_0_0j2
  · exact n776_0_0j3
  · exact n776_0_0j4
  · exact n776_0_0j5
  · exact n776_0_0j6
  · exact n776_0_0j7
  · exact n776_0_0j8
  · exact n776_0_0j9
  · exact n776_0_0j10
private theorem n777_0_0j0 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨43,200,by decide,by decide⟩ : ℚ) (⟨11,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n777_0_0v (by simp) n777_0_0t0
private theorem n777_0_0j1 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨43,200,by decide,by decide⟩ : ℚ) (⟨11,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n777_0_0v (by simp) n777_0_0t1
private theorem n777_0_0j2 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨43,200,by decide,by decide⟩ : ℚ) (⟨11,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n777_0_0v (by simp) n777_0_0t2
private theorem n777_0_0j3 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨43,200,by decide,by decide⟩ : ℚ) (⟨11,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n777_0_0v (by simp) n777_0_0t3
private theorem n777_0_0j5 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨43,200,by decide,by decide⟩ : ℚ) (⟨11,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n777_0_0v (by simp) n777_0_0t5
private theorem n777_0_0j7 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨43,200,by decide,by decide⟩ : ℚ) (⟨11,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n777_0_0v (by simp) n777_0_0t7
private theorem n777_0_0j8 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨43,200,by decide,by decide⟩ : ℚ) (⟨11,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n777_0_0v (by simp) n777_0_0t8
private theorem n777_0_0j9 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨43,200,by decide,by decide⟩ : ℚ) (⟨11,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n777_0_0v (by simp) n777_0_0t9
private theorem n777_1_0j6 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨43,200,by decide,by decide⟩ : ℚ) (⟨87,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes43) n777_1_0v (fun _ => activeSpan43) n777_1_0t6
private theorem n777_2_2j6 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨87,400,by decide,by decide⟩ : ℚ) (⟨1403,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes43) n777_2_2v (fun _ => activeSpan43) n777_2_2t6
private theorem n777_2_3j6 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨1403,6400,by decide,by decide⟩ : ℚ) (⟨11,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes43) n777_2_3v (fun _ => activeSpan43) n777_2_3t6
private theorem n777_1_1j6 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨87,400,by decide,by decide⟩ : ℚ) (⟨11,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n777_2_2j6 n777_2_3j6
private theorem n777_0_0j6 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨43,200,by decide,by decide⟩ : ℚ) (⟨11,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n777_1_0j6 n777_1_1j6
private theorem n777_0_0j4 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨43,200,by decide,by decide⟩ : ℚ) (⟨11,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion50.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue777_valid endpointValue778_valid endpointPass777_4
private theorem n777_0_0j10 : SpanFeatureComponent (atomOwner ⟨777,by decide⟩) 43 (⟨43,200,by decide,by decide⟩ : ℚ) (⟨11,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion271.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue777_valid endpointValue778_valid endpointPass777_10
theorem atomReplay777 : Numerics.SpanFeatureBounds (atomOwner ⟨777,by decide⟩) (atomSpan ⟨777,by decide⟩) (atomLeft ⟨777,by decide⟩) (atomRight ⟨777,by decide⟩) := by
  have hs : atomSpan ⟨777,by decide⟩ = 43 := by decide +kernel
  have hl : atomLeft ⟨777,by decide⟩ = (⟨43,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨777,by decide⟩ = (⟨11,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n777_0_0j0
  · exact n777_0_0j1
  · exact n777_0_0j2
  · exact n777_0_0j3
  · exact n777_0_0j4
  · exact n777_0_0j5
  · exact n777_0_0j6
  · exact n777_0_0j7
  · exact n777_0_0j8
  · exact n777_0_0j9
  · exact n777_0_0j10
private theorem n778_0_0j0 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨9,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n778_0_0v (by simp) n778_0_0t0
private theorem n778_0_0j1 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨9,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n778_0_0v (by simp) n778_0_0t1
private theorem n778_0_0j2 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨9,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n778_0_0v (by simp) n778_0_0t2
private theorem n778_0_0j3 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨9,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n778_0_0v (by simp) n778_0_0t3
private theorem n778_0_0j7 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨9,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n778_0_0v (by simp) n778_0_0t7
private theorem n778_0_0j8 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨9,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n778_0_0v (by simp) n778_0_0t8
private theorem n778_0_0j9 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨9,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n778_0_0v (by simp) n778_0_0t9
private theorem n778_3_0j5 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨451,2048,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n778_3_0v (by simp) n778_3_0t5
private theorem n778_3_0j6 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨451,2048,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes44) n778_3_0v (fun _ => activeSpan44) n778_3_0t6
private theorem n778_3_1j5 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨451,2048,by decide,by decide⟩ : ℚ) (⟨1413,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n778_3_1v (by simp) n778_3_1t5
private theorem n778_3_1j6 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨451,2048,by decide,by decide⟩ : ℚ) (⟨1413,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes44) n778_3_1v (fun _ => activeSpan44) n778_3_1t6
private theorem n778_2_0j5 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨1413,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n778_3_0j5 n778_3_1j5
private theorem n778_2_0j6 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨1413,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n778_3_0j6 n778_3_1j6
private theorem n778_2_1j5 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨1413,6400,by decide,by decide⟩ : ℚ) (⟨89,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n778_2_1v (by simp) n778_2_1t5
private theorem n778_3_2j6 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨1413,6400,by decide,by decide⟩ : ℚ) (⟨2269,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes44) n778_3_2v (fun _ => activeSpan44) n778_3_2t6
private theorem n778_4_6j6 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨2269,10240,by decide,by decide⟩ : ℚ) (⟨18189,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes44) n778_4_6v (fun _ => activeSpan44) n778_4_6t6
private theorem n778_4_7j6 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨18189,81920,by decide,by decide⟩ : ℚ) (⟨89,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes44) n778_4_7v (fun _ => activeSpan44) n778_4_7t6
private theorem n778_3_3j6 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨2269,10240,by decide,by decide⟩ : ℚ) (⟨89,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n778_4_6j6 n778_4_7j6
private theorem n778_2_1j6 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨1413,6400,by decide,by decide⟩ : ℚ) (⟨89,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n778_3_2j6 n778_3_3j6
private theorem n778_1_0j5 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨89,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n778_2_0j5 n778_2_1j5
private theorem n778_1_0j6 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨89,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n778_2_0j6 n778_2_1j6
private theorem n778_1_1j5 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨89,400,by decide,by decide⟩ : ℚ) (⟨9,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n778_1_1v (by simp) n778_1_1t5
private theorem n778_1_1j6 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨89,400,by decide,by decide⟩ : ℚ) (⟨9,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes44) n778_1_1v (fun _ => activeSpan44) n778_1_1t6
private theorem n778_0_0j5 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨9,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n778_1_0j5 n778_1_1j5
private theorem n778_0_0j6 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨9,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n778_1_0j6 n778_1_1j6
private theorem n778_0_0j4 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨9,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion51.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue778_valid endpointValue779_valid endpointPass778_4
private theorem n778_0_0j10 : SpanFeatureComponent (atomOwner ⟨778,by decide⟩) 44 (⟨11,50,by decide,by decide⟩ : ℚ) (⟨9,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion272.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue778_valid endpointValue779_valid endpointPass778_10
theorem atomReplay778 : Numerics.SpanFeatureBounds (atomOwner ⟨778,by decide⟩) (atomSpan ⟨778,by decide⟩) (atomLeft ⟨778,by decide⟩) (atomRight ⟨778,by decide⟩) := by
  have hs : atomSpan ⟨778,by decide⟩ = 44 := by decide +kernel
  have hl : atomLeft ⟨778,by decide⟩ = (⟨11,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨778,by decide⟩ = (⟨9,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n778_0_0j0
  · exact n778_0_0j1
  · exact n778_0_0j2
  · exact n778_0_0j3
  · exact n778_0_0j4
  · exact n778_0_0j5
  · exact n778_0_0j6
  · exact n778_0_0j7
  · exact n778_0_0j8
  · exact n778_0_0j9
  · exact n778_0_0j10
private theorem n779_0_0j0 : SpanFeatureComponent (atomOwner ⟨779,by decide⟩) 45 (⟨9,40,by decide,by decide⟩ : ℚ) (⟨611,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n779_0_0v (by simp) n779_0_0t0
private theorem n779_0_0j1 : SpanFeatureComponent (atomOwner ⟨779,by decide⟩) 45 (⟨9,40,by decide,by decide⟩ : ℚ) (⟨611,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n779_0_0v (by simp) n779_0_0t1
private theorem n779_0_0j2 : SpanFeatureComponent (atomOwner ⟨779,by decide⟩) 45 (⟨9,40,by decide,by decide⟩ : ℚ) (⟨611,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n779_0_0v (by simp) n779_0_0t2
private theorem n779_0_0j3 : SpanFeatureComponent (atomOwner ⟨779,by decide⟩) 45 (⟨9,40,by decide,by decide⟩ : ℚ) (⟨611,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n779_0_0v (by simp) n779_0_0t3
private theorem n779_0_0j5 : SpanFeatureComponent (atomOwner ⟨779,by decide⟩) 45 (⟨9,40,by decide,by decide⟩ : ℚ) (⟨611,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n779_0_0v (by simp) n779_0_0t5
private theorem n779_0_0j6 : SpanFeatureComponent (atomOwner ⟨779,by decide⟩) 45 (⟨9,40,by decide,by decide⟩ : ℚ) (⟨611,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes45) n779_0_0v (fun _ => activeSpan45) n779_0_0t6
private theorem n779_0_0j7 : SpanFeatureComponent (atomOwner ⟨779,by decide⟩) 45 (⟨9,40,by decide,by decide⟩ : ℚ) (⟨611,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n779_0_0v (by simp) n779_0_0t7
private theorem n779_0_0j8 : SpanFeatureComponent (atomOwner ⟨779,by decide⟩) 45 (⟨9,40,by decide,by decide⟩ : ℚ) (⟨611,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n779_0_0v (by simp) n779_0_0t8
private theorem n779_0_0j9 : SpanFeatureComponent (atomOwner ⟨779,by decide⟩) 45 (⟨9,40,by decide,by decide⟩ : ℚ) (⟨611,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n779_0_0v (by simp) n779_0_0t9
private theorem n779_0_0j4 : SpanFeatureComponent (atomOwner ⟨779,by decide⟩) 45 (⟨9,40,by decide,by decide⟩ : ℚ) (⟨611,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion52.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue779_valid endpointValue780_valid endpointPass779_4
private theorem n779_0_0j10 : SpanFeatureComponent (atomOwner ⟨779,by decide⟩) 45 (⟨9,40,by decide,by decide⟩ : ℚ) (⟨611,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion273.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue779_valid endpointValue780_valid endpointPass779_10
theorem atomReplay779 : Numerics.SpanFeatureBounds (atomOwner ⟨779,by decide⟩) (atomSpan ⟨779,by decide⟩) (atomLeft ⟨779,by decide⟩) (atomRight ⟨779,by decide⟩) := by
  have hs : atomSpan ⟨779,by decide⟩ = 45 := by decide +kernel
  have hl : atomLeft ⟨779,by decide⟩ = (⟨9,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨779,by decide⟩ = (⟨611,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n779_0_0j0
  · exact n779_0_0j1
  · exact n779_0_0j2
  · exact n779_0_0j3
  · exact n779_0_0j4
  · exact n779_0_0j5
  · exact n779_0_0j6
  · exact n779_0_0j7
  · exact n779_0_0j8
  · exact n779_0_0j9
  · exact n779_0_0j10
private theorem n780_0_0j0 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨23,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n780_0_0v (by simp) n780_0_0t0
private theorem n780_0_0j1 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨23,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n780_0_0v (by simp) n780_0_0t1
private theorem n780_0_0j2 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨23,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n780_0_0v (by simp) n780_0_0t2
private theorem n780_0_0j3 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨23,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n780_0_0v (by simp) n780_0_0t3
private theorem n780_0_0j7 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨23,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n780_0_0v (by simp) n780_0_0t7
private theorem n780_0_0j8 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨23,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n780_0_0v (by simp) n780_0_0t8
private theorem n780_0_0j9 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨23,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n780_0_0v (by simp) n780_0_0t9
private theorem n780_1_0j6 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨247,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes45) n780_1_0v (fun _ => activeSpan45) n780_1_0t6
private theorem n780_3_0j5 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨7841,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n780_3_0v (by simp) n780_3_0t5
private theorem n780_3_1j5 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨7841,34560,by decide,by decide⟩ : ℚ) (⟨91,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n780_3_1v (by simp) n780_3_1t5
private theorem n780_2_0j5 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨91,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n780_3_0j5 n780_3_1j5
private theorem n780_2_1j5 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨91,400,by decide,by decide⟩ : ℚ) (⟨247,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n780_2_1v (by simp) n780_2_1t5
private theorem n780_1_0j5 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨247,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n780_2_0j5 n780_2_1j5
private theorem n780_1_1j5 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨247,1080,by decide,by decide⟩ : ℚ) (⟨23,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n780_1_1v (by simp) n780_1_1t5
private theorem n780_2_2j6 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨247,1080,by decide,by decide⟩ : ℚ) (⟨31,135,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes45) n780_2_2v (fun _ => activeSpan45) n780_2_2t6
private theorem n780_2_3j6 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨31,135,by decide,by decide⟩ : ℚ) (⟨23,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes45) n780_2_3v (fun _ => activeSpan45) n780_2_3t6
private theorem n780_1_1j6 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨247,1080,by decide,by decide⟩ : ℚ) (⟨23,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n780_2_2j6 n780_2_3j6
private theorem n780_0_0j5 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨23,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n780_1_0j5 n780_1_1j5
private theorem n780_0_0j6 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨23,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n780_1_0j6 n780_1_1j6
private theorem n780_0_0j4 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨23,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion52.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue780_valid endpointValue781_valid endpointPass780_4
private theorem n780_0_0j10 : SpanFeatureComponent (atomOwner ⟨780,by decide⟩) 45 (⟨611,2700,by decide,by decide⟩ : ℚ) (⟨23,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion273.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue780_valid endpointValue781_valid endpointPass780_10
theorem atomReplay780 : Numerics.SpanFeatureBounds (atomOwner ⟨780,by decide⟩) (atomSpan ⟨780,by decide⟩) (atomLeft ⟨780,by decide⟩) (atomRight ⟨780,by decide⟩) := by
  have hs : atomSpan ⟨780,by decide⟩ = 45 := by decide +kernel
  have hl : atomLeft ⟨780,by decide⟩ = (⟨611,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨780,by decide⟩ = (⟨23,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n780_0_0j0
  · exact n780_0_0j1
  · exact n780_0_0j2
  · exact n780_0_0j3
  · exact n780_0_0j4
  · exact n780_0_0j5
  · exact n780_0_0j6
  · exact n780_0_0j7
  · exact n780_0_0j8
  · exact n780_0_0j9
  · exact n780_0_0j10
private theorem n781_0_0j0 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨631,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n781_0_0v (by simp) n781_0_0t0
private theorem n781_0_0j1 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨631,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n781_0_0v (by simp) n781_0_0t1
private theorem n781_0_0j2 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨631,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n781_0_0v (by simp) n781_0_0t2
private theorem n781_0_0j3 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨631,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n781_0_0v (by simp) n781_0_0t3
private theorem n781_0_0j7 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨631,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n781_0_0v (by simp) n781_0_0t7
private theorem n781_0_0j8 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨631,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n781_0_0v (by simp) n781_0_0t8
private theorem n781_0_0j9 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨631,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n781_0_0v (by simp) n781_0_0t9
private theorem n781_1_0j6 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨1249,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes46) n781_1_0v (fun _ => activeSpan46) n781_1_0t6
private theorem n781_3_0j5 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨39761,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n781_3_0v (by simp) n781_3_0t5
private theorem n781_3_1j5 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨39761,172800,by decide,by decide⟩ : ℚ) (⟨311,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n781_3_1v (by simp) n781_3_1t5
private theorem n781_2_0j5 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨311,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n781_3_0j5 n781_3_1j5
private theorem n781_2_1j5 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨311,1350,by decide,by decide⟩ : ℚ) (⟨1249,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n781_2_1v (by simp) n781_2_1t5
private theorem n781_1_0j5 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨1249,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n781_2_0j5 n781_2_1j5
private theorem n781_1_1j5 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨1249,5400,by decide,by decide⟩ : ℚ) (⟨631,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n781_1_1v (by simp) n781_1_1t5
private theorem n781_2_2j6 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨1249,5400,by decide,by decide⟩ : ℚ) (⟨93,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes46) n781_2_2v (fun _ => activeSpan46) n781_2_2t6
private theorem n781_2_3j6 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨93,400,by decide,by decide⟩ : ℚ) (⟨631,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes46) n781_2_3v (fun _ => activeSpan46) n781_2_3t6
private theorem n781_1_1j6 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨1249,5400,by decide,by decide⟩ : ℚ) (⟨631,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n781_2_2j6 n781_2_3j6
private theorem n781_0_0j5 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨631,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n781_1_0j5 n781_1_1j5
private theorem n781_0_0j6 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨631,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n781_1_0j6 n781_1_1j6
private theorem n781_0_0j4 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨631,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion53.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue781_valid endpointValue782_valid endpointPass781_4
private theorem n781_0_0j10 : SpanFeatureComponent (atomOwner ⟨781,by decide⟩) 46 (⟨23,100,by decide,by decide⟩ : ℚ) (⟨631,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion274.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue781_valid endpointValue782_valid endpointPass781_10
theorem atomReplay781 : Numerics.SpanFeatureBounds (atomOwner ⟨781,by decide⟩) (atomSpan ⟨781,by decide⟩) (atomLeft ⟨781,by decide⟩) (atomRight ⟨781,by decide⟩) := by
  have hs : atomSpan ⟨781,by decide⟩ = 46 := by decide +kernel
  have hl : atomLeft ⟨781,by decide⟩ = (⟨23,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨781,by decide⟩ = (⟨631,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n781_0_0j0
  · exact n781_0_0j1
  · exact n781_0_0j2
  · exact n781_0_0j3
  · exact n781_0_0j4
  · exact n781_0_0j5
  · exact n781_0_0j6
  · exact n781_0_0j7
  · exact n781_0_0j8
  · exact n781_0_0j9
  · exact n781_0_0j10
private theorem n782_0_0j0 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨631,2700,by decide,by decide⟩ : ℚ) (⟨47,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n782_0_0v (by simp) n782_0_0t0
private theorem n782_0_0j1 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨631,2700,by decide,by decide⟩ : ℚ) (⟨47,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n782_0_0v (by simp) n782_0_0t1
private theorem n782_0_0j2 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨631,2700,by decide,by decide⟩ : ℚ) (⟨47,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n782_0_0v (by simp) n782_0_0t2
private theorem n782_0_0j3 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨631,2700,by decide,by decide⟩ : ℚ) (⟨47,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n782_0_0v (by simp) n782_0_0t3
private theorem n782_0_0j6 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨631,2700,by decide,by decide⟩ : ℚ) (⟨47,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes46) n782_0_0v (fun _ => activeSpan46) n782_0_0t6
private theorem n782_0_0j7 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨631,2700,by decide,by decide⟩ : ℚ) (⟨47,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n782_0_0v (by simp) n782_0_0t7
private theorem n782_0_0j8 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨631,2700,by decide,by decide⟩ : ℚ) (⟨47,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n782_0_0v (by simp) n782_0_0t8
private theorem n782_0_0j9 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨631,2700,by decide,by decide⟩ : ℚ) (⟨47,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n782_0_0v (by simp) n782_0_0t9
private theorem n782_2_0j5 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨631,2700,by decide,by decide⟩ : ℚ) (⟨1499,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n782_2_0v (by simp) n782_2_0t5
private theorem n782_2_1j5 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨1499,6400,by decide,by decide⟩ : ℚ) (⟨1267,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n782_2_1v (by simp) n782_2_1t5
private theorem n782_1_0j5 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨631,2700,by decide,by decide⟩ : ℚ) (⟨1267,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n782_2_0j5 n782_2_1j5
private theorem n782_1_1j5 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨1267,5400,by decide,by decide⟩ : ℚ) (⟨47,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n782_1_1v (by simp) n782_1_1t5
private theorem n782_0_0j5 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨631,2700,by decide,by decide⟩ : ℚ) (⟨47,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n782_1_0j5 n782_1_1j5
private theorem n782_0_0j4 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨631,2700,by decide,by decide⟩ : ℚ) (⟨47,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion53.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue782_valid endpointValue783_valid endpointPass782_4
private theorem n782_0_0j10 : SpanFeatureComponent (atomOwner ⟨782,by decide⟩) 46 (⟨631,2700,by decide,by decide⟩ : ℚ) (⟨47,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion274.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue782_valid endpointValue783_valid endpointPass782_10
theorem atomReplay782 : Numerics.SpanFeatureBounds (atomOwner ⟨782,by decide⟩) (atomSpan ⟨782,by decide⟩) (atomLeft ⟨782,by decide⟩) (atomRight ⟨782,by decide⟩) := by
  have hs : atomSpan ⟨782,by decide⟩ = 46 := by decide +kernel
  have hl : atomLeft ⟨782,by decide⟩ = (⟨631,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨782,by decide⟩ = (⟨47,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n782_0_0j0
  · exact n782_0_0j1
  · exact n782_0_0j2
  · exact n782_0_0j3
  · exact n782_0_0j4
  · exact n782_0_0j5
  · exact n782_0_0j6
  · exact n782_0_0j7
  · exact n782_0_0j8
  · exact n782_0_0j9
  · exact n782_0_0j10
private theorem n783_0_0j0 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨47,200,by decide,by decide⟩ : ℚ) (⟨6,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n783_0_0v (by simp) n783_0_0t0
private theorem n783_0_0j1 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨47,200,by decide,by decide⟩ : ℚ) (⟨6,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n783_0_0v (by simp) n783_0_0t1
private theorem n783_0_0j2 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨47,200,by decide,by decide⟩ : ℚ) (⟨6,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n783_0_0v (by simp) n783_0_0t2
private theorem n783_0_0j3 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨47,200,by decide,by decide⟩ : ℚ) (⟨6,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n783_0_0v (by simp) n783_0_0t3
private theorem n783_0_0j5 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨47,200,by decide,by decide⟩ : ℚ) (⟨6,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n783_0_0v (by simp) n783_0_0t5
private theorem n783_0_0j7 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨47,200,by decide,by decide⟩ : ℚ) (⟨6,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n783_0_0v (by simp) n783_0_0t7
private theorem n783_0_0j8 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨47,200,by decide,by decide⟩ : ℚ) (⟨6,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n783_0_0v (by simp) n783_0_0t8
private theorem n783_0_0j9 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨47,200,by decide,by decide⟩ : ℚ) (⟨6,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n783_0_0v (by simp) n783_0_0t9
private theorem n783_1_0j6 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨47,200,by decide,by decide⟩ : ℚ) (⟨19,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes47) n783_1_0v (fun _ => activeSpan47) n783_1_0t6
private theorem n783_2_2j6 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨19,80,by decide,by decide⟩ : ℚ) (⟨1531,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes47) n783_2_2v (fun _ => activeSpan47) n783_2_2t6
private theorem n783_2_3j6 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨1531,6400,by decide,by decide⟩ : ℚ) (⟨6,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes47) n783_2_3v (fun _ => activeSpan47) n783_2_3t6
private theorem n783_1_1j6 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨19,80,by decide,by decide⟩ : ℚ) (⟨6,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n783_2_2j6 n783_2_3j6
private theorem n783_0_0j6 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨47,200,by decide,by decide⟩ : ℚ) (⟨6,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n783_1_0j6 n783_1_1j6
private theorem n783_0_0j4 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨47,200,by decide,by decide⟩ : ℚ) (⟨6,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion54.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue783_valid endpointValue784_valid endpointPass783_4
private theorem n783_0_0j10 : SpanFeatureComponent (atomOwner ⟨783,by decide⟩) 47 (⟨47,200,by decide,by decide⟩ : ℚ) (⟨6,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion275.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue783_valid endpointValue784_valid endpointPass783_10
theorem atomReplay783 : Numerics.SpanFeatureBounds (atomOwner ⟨783,by decide⟩) (atomSpan ⟨783,by decide⟩) (atomLeft ⟨783,by decide⟩) (atomRight ⟨783,by decide⟩) := by
  have hs : atomSpan ⟨783,by decide⟩ = 47 := by decide +kernel
  have hl : atomLeft ⟨783,by decide⟩ = (⟨47,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨783,by decide⟩ = (⟨6,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n783_0_0j0
  · exact n783_0_0j1
  · exact n783_0_0j2
  · exact n783_0_0j3
  · exact n783_0_0j4
  · exact n783_0_0j5
  · exact n783_0_0j6
  · exact n783_0_0j7
  · exact n783_0_0j8
  · exact n783_0_0j9
  · exact n783_0_0j10
private theorem n784_0_0j0 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨49,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n784_0_0v (by simp) n784_0_0t0
private theorem n784_0_0j1 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨49,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n784_0_0v (by simp) n784_0_0t1
private theorem n784_0_0j2 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨49,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n784_0_0v (by simp) n784_0_0t2
private theorem n784_0_0j3 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨49,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n784_0_0v (by simp) n784_0_0t3
private theorem n784_0_0j7 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨49,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n784_0_0v (by simp) n784_0_0t7
private theorem n784_0_0j8 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨49,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n784_0_0v (by simp) n784_0_0t8
private theorem n784_0_0j9 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨49,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n784_0_0v (by simp) n784_0_0t9
private theorem n784_3_0j5 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨12299,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n784_3_0v (by simp) n784_3_0t5
private theorem n784_3_0j6 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨12299,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes48) n784_3_0v (fun _ => activeSpan48) n784_3_0t6
private theorem n784_3_1j5 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨12299,51200,by decide,by decide⟩ : ℚ) (⟨1541,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n784_3_1v (by simp) n784_3_1t5
private theorem n784_3_1j6 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨12299,51200,by decide,by decide⟩ : ℚ) (⟨1541,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes48) n784_3_1v (fun _ => activeSpan48) n784_3_1t6
private theorem n784_2_0j5 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨1541,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n784_3_0j5 n784_3_1j5
private theorem n784_2_0j6 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨1541,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n784_3_0j6 n784_3_1j6
private theorem n784_2_1j5 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨1541,6400,by decide,by decide⟩ : ℚ) (⟨97,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n784_2_1v (by simp) n784_2_1t5
private theorem n784_2_1j6 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨1541,6400,by decide,by decide⟩ : ℚ) (⟨97,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes48) n784_2_1v (fun _ => activeSpan48) n784_2_1t6
private theorem n784_1_0j5 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨97,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n784_2_0j5 n784_2_1j5
private theorem n784_1_0j6 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨97,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n784_2_0j6 n784_2_1j6
private theorem n784_1_1j5 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨97,400,by decide,by decide⟩ : ℚ) (⟨49,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n784_1_1v (by simp) n784_1_1t5
private theorem n784_1_1j6 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨97,400,by decide,by decide⟩ : ℚ) (⟨49,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes48) n784_1_1v (fun _ => activeSpan48) n784_1_1t6
private theorem n784_0_0j5 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨49,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n784_1_0j5 n784_1_1j5
private theorem n784_0_0j6 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨49,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n784_1_0j6 n784_1_1j6
private theorem n784_0_0j4 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨49,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion55.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue784_valid endpointValue785_valid endpointPass784_4
private theorem n784_0_0j10 : SpanFeatureComponent (atomOwner ⟨784,by decide⟩) 48 (⟨6,25,by decide,by decide⟩ : ℚ) (⟨49,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion276.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue784_valid endpointValue785_valid endpointPass784_10
theorem atomReplay784 : Numerics.SpanFeatureBounds (atomOwner ⟨784,by decide⟩) (atomSpan ⟨784,by decide⟩) (atomLeft ⟨784,by decide⟩) (atomRight ⟨784,by decide⟩) := by
  have hs : atomSpan ⟨784,by decide⟩ = 48 := by decide +kernel
  have hl : atomLeft ⟨784,by decide⟩ = (⟨6,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨784,by decide⟩ = (⟨49,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n784_0_0j0
  · exact n784_0_0j1
  · exact n784_0_0j2
  · exact n784_0_0j3
  · exact n784_0_0j4
  · exact n784_0_0j5
  · exact n784_0_0j6
  · exact n784_0_0j7
  · exact n784_0_0j8
  · exact n784_0_0j9
  · exact n784_0_0j10
private theorem n785_0_0j0 : SpanFeatureComponent (atomOwner ⟨785,by decide⟩) 49 (⟨49,200,by decide,by decide⟩ : ℚ) (⟨133,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n785_0_0v (by simp) n785_0_0t0
private theorem n785_0_0j1 : SpanFeatureComponent (atomOwner ⟨785,by decide⟩) 49 (⟨49,200,by decide,by decide⟩ : ℚ) (⟨133,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n785_0_0v (by simp) n785_0_0t1
private theorem n785_0_0j2 : SpanFeatureComponent (atomOwner ⟨785,by decide⟩) 49 (⟨49,200,by decide,by decide⟩ : ℚ) (⟨133,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n785_0_0v (by simp) n785_0_0t2
private theorem n785_0_0j3 : SpanFeatureComponent (atomOwner ⟨785,by decide⟩) 49 (⟨49,200,by decide,by decide⟩ : ℚ) (⟨133,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n785_0_0v (by simp) n785_0_0t3
private theorem n785_0_0j5 : SpanFeatureComponent (atomOwner ⟨785,by decide⟩) 49 (⟨49,200,by decide,by decide⟩ : ℚ) (⟨133,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n785_0_0v (by simp) n785_0_0t5
private theorem n785_0_0j6 : SpanFeatureComponent (atomOwner ⟨785,by decide⟩) 49 (⟨49,200,by decide,by decide⟩ : ℚ) (⟨133,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes49) n785_0_0v (fun _ => activeSpan49) n785_0_0t6
private theorem n785_0_0j7 : SpanFeatureComponent (atomOwner ⟨785,by decide⟩) 49 (⟨49,200,by decide,by decide⟩ : ℚ) (⟨133,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n785_0_0v (by simp) n785_0_0t7
private theorem n785_0_0j8 : SpanFeatureComponent (atomOwner ⟨785,by decide⟩) 49 (⟨49,200,by decide,by decide⟩ : ℚ) (⟨133,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n785_0_0v (by simp) n785_0_0t8
private theorem n785_0_0j9 : SpanFeatureComponent (atomOwner ⟨785,by decide⟩) 49 (⟨49,200,by decide,by decide⟩ : ℚ) (⟨133,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n785_0_0v (by simp) n785_0_0t9
private theorem n785_0_0j4 : SpanFeatureComponent (atomOwner ⟨785,by decide⟩) 49 (⟨49,200,by decide,by decide⟩ : ℚ) (⟨133,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion56.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue785_valid endpointValue786_valid endpointPass785_4
private theorem n785_0_0j10 : SpanFeatureComponent (atomOwner ⟨785,by decide⟩) 49 (⟨49,200,by decide,by decide⟩ : ℚ) (⟨133,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion277.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue785_valid endpointValue786_valid endpointPass785_10
theorem atomReplay785 : Numerics.SpanFeatureBounds (atomOwner ⟨785,by decide⟩) (atomSpan ⟨785,by decide⟩) (atomLeft ⟨785,by decide⟩) (atomRight ⟨785,by decide⟩) := by
  have hs : atomSpan ⟨785,by decide⟩ = 49 := by decide +kernel
  have hl : atomLeft ⟨785,by decide⟩ = (⟨49,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨785,by decide⟩ = (⟨133,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n785_0_0j0
  · exact n785_0_0j1
  · exact n785_0_0j2
  · exact n785_0_0j3
  · exact n785_0_0j4
  · exact n785_0_0j5
  · exact n785_0_0j6
  · exact n785_0_0j7
  · exact n785_0_0j8
  · exact n785_0_0j9
  · exact n785_0_0j10
private theorem n786_0_0j0 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨1,4,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n786_0_0v (by simp) n786_0_0t0
private theorem n786_0_0j1 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨1,4,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n786_0_0v (by simp) n786_0_0t1
private theorem n786_0_0j2 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨1,4,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n786_0_0v (by simp) n786_0_0t2
private theorem n786_0_0j3 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨1,4,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n786_0_0v (by simp) n786_0_0t3
private theorem n786_0_0j7 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨1,4,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n786_0_0v (by simp) n786_0_0t7
private theorem n786_0_0j8 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨1,4,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n786_0_0v (by simp) n786_0_0t8
private theorem n786_0_0j9 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨1,4,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n786_0_0v (by simp) n786_0_0t9
private theorem n786_2_0j6 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨99,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes49) n786_2_0v (fun _ => activeSpan49) n786_2_0t6
private theorem n786_4_0j5 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨505,2048,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n786_4_0v (by simp) n786_4_0t5
private theorem n786_4_1j5 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨505,2048,by decide,by decide⟩ : ℚ) (⟨42661,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n786_4_1v (by simp) n786_4_1t5
private theorem n786_3_0j5 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨42661,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n786_4_0j5 n786_4_1j5
private theorem n786_3_1j5 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨42661,172800,by decide,by decide⟩ : ℚ) (⟨99,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n786_3_1v (by simp) n786_3_1t5
private theorem n786_2_0j5 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨99,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n786_3_0j5 n786_3_1j5
private theorem n786_2_1j5 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨99,400,by decide,by decide⟩ : ℚ) (⟨1343,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n786_2_1v (by simp) n786_2_1t5
private theorem n786_2_1j6 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨99,400,by decide,by decide⟩ : ℚ) (⟨1343,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes49) n786_2_1v (fun _ => activeSpan49) n786_2_1t6
private theorem n786_1_0j5 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨1343,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n786_2_0j5 n786_2_1j5
private theorem n786_1_0j6 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨1343,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n786_2_0j6 n786_2_1j6
private theorem n786_1_1j5 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨1343,5400,by decide,by decide⟩ : ℚ) (⟨1,4,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n786_1_1v (by simp) n786_1_1t5
private theorem n786_2_2j6 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨1343,5400,by decide,by decide⟩ : ℚ) (⟨337,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes49) n786_2_2v (fun _ => activeSpan49) n786_2_2t6
private theorem n786_2_3j6 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨337,1350,by decide,by decide⟩ : ℚ) (⟨1,4,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes49) n786_2_3v (fun _ => activeSpan49) n786_2_3t6
private theorem n786_1_1j6 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨1343,5400,by decide,by decide⟩ : ℚ) (⟨1,4,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n786_2_2j6 n786_2_3j6
private theorem n786_0_0j5 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨1,4,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n786_1_0j5 n786_1_1j5
private theorem n786_0_0j6 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨1,4,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n786_1_0j6 n786_1_1j6
private theorem n786_0_0j4 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨1,4,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion56.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue786_valid endpointValue787_valid endpointPass786_4
private theorem n786_0_0j10 : SpanFeatureComponent (atomOwner ⟨786,by decide⟩) 49 (⟨133,540,by decide,by decide⟩ : ℚ) (⟨1,4,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion277.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue786_valid endpointValue787_valid endpointPass786_10
theorem atomReplay786 : Numerics.SpanFeatureBounds (atomOwner ⟨786,by decide⟩) (atomSpan ⟨786,by decide⟩) (atomLeft ⟨786,by decide⟩) (atomRight ⟨786,by decide⟩) := by
  have hs : atomSpan ⟨786,by decide⟩ = 49 := by decide +kernel
  have hl : atomLeft ⟨786,by decide⟩ = (⟨133,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨786,by decide⟩ = (⟨1,4,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n786_0_0j0
  · exact n786_0_0j1
  · exact n786_0_0j2
  · exact n786_0_0j3
  · exact n786_0_0j4
  · exact n786_0_0j5
  · exact n786_0_0j6
  · exact n786_0_0j7
  · exact n786_0_0j8
  · exact n786_0_0j9
  · exact n786_0_0j10
private theorem n787_0_0j0 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨137,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n787_0_0v (by simp) n787_0_0t0
private theorem n787_0_0j1 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨137,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n787_0_0v (by simp) n787_0_0t1
private theorem n787_0_0j2 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨137,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n787_0_0v (by simp) n787_0_0t2
private theorem n787_0_0j3 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨137,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n787_0_0v (by simp) n787_0_0t3
private theorem n787_0_0j7 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨137,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n787_0_0v (by simp) n787_0_0t7
private theorem n787_0_0j8 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨137,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n787_0_0v (by simp) n787_0_0t8
private theorem n787_0_0j9 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨137,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n787_0_0v (by simp) n787_0_0t9
private theorem n787_2_0j5 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨169,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n787_2_0v (by simp) n787_2_0t5
private theorem n787_2_0j6 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨169,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes50) n787_2_0v (fun _ => activeSpan50) n787_2_0t6
private theorem n787_2_1j5 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨169,675,by decide,by decide⟩ : ℚ) (⟨1357,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n787_2_1v (by simp) n787_2_1t5
private theorem n787_2_1j6 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨169,675,by decide,by decide⟩ : ℚ) (⟨1357,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes50) n787_2_1v (fun _ => activeSpan50) n787_2_1t6
private theorem n787_1_0j5 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨1357,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n787_2_0j5 n787_2_1j5
private theorem n787_1_0j6 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨1357,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n787_2_0j6 n787_2_1j6
private theorem n787_1_1j5 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1357,5400,by decide,by decide⟩ : ℚ) (⟨137,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n787_1_1v (by simp) n787_1_1t5
private theorem n787_2_2j6 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1357,5400,by decide,by decide⟩ : ℚ) (⟨101,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes50) n787_2_2v (fun _ => activeSpan50) n787_2_2t6
private theorem n787_2_3j6 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨101,400,by decide,by decide⟩ : ℚ) (⟨137,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes50) n787_2_3v (fun _ => activeSpan50) n787_2_3t6
private theorem n787_1_1j6 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1357,5400,by decide,by decide⟩ : ℚ) (⟨137,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n787_2_2j6 n787_2_3j6
private theorem n787_0_0j5 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨137,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n787_1_0j5 n787_1_1j5
private theorem n787_0_0j6 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨137,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n787_1_0j6 n787_1_1j6
private theorem n787_0_0j4 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨137,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion57.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue787_valid endpointValue788_valid endpointPass787_4
private theorem n787_0_0j10 : SpanFeatureComponent (atomOwner ⟨787,by decide⟩) 50 (⟨1,4,by decide,by decide⟩ : ℚ) (⟨137,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion278.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue787_valid endpointValue788_valid endpointPass787_10
theorem atomReplay787 : Numerics.SpanFeatureBounds (atomOwner ⟨787,by decide⟩) (atomSpan ⟨787,by decide⟩) (atomLeft ⟨787,by decide⟩) (atomRight ⟨787,by decide⟩) := by
  have hs : atomSpan ⟨787,by decide⟩ = 50 := by decide +kernel
  have hl : atomLeft ⟨787,by decide⟩ = (⟨1,4,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨787,by decide⟩ = (⟨137,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n787_0_0j0
  · exact n787_0_0j1
  · exact n787_0_0j2
  · exact n787_0_0j3
  · exact n787_0_0j4
  · exact n787_0_0j5
  · exact n787_0_0j6
  · exact n787_0_0j7
  · exact n787_0_0j8
  · exact n787_0_0j9
  · exact n787_0_0j10
private theorem n788_0_0j0 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨137,540,by decide,by decide⟩ : ℚ) (⟨51,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n788_0_0v (by simp) n788_0_0t0
private theorem n788_0_0j1 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨137,540,by decide,by decide⟩ : ℚ) (⟨51,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n788_0_0v (by simp) n788_0_0t1
private theorem n788_0_0j2 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨137,540,by decide,by decide⟩ : ℚ) (⟨51,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n788_0_0v (by simp) n788_0_0t2
private theorem n788_0_0j3 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨137,540,by decide,by decide⟩ : ℚ) (⟨51,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n788_0_0v (by simp) n788_0_0t3
private theorem n788_0_0j6 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨137,540,by decide,by decide⟩ : ℚ) (⟨51,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes50) n788_0_0v (fun _ => activeSpan50) n788_0_0t6
private theorem n788_0_0j7 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨137,540,by decide,by decide⟩ : ℚ) (⟨51,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n788_0_0v (by simp) n788_0_0t7
private theorem n788_0_0j8 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨137,540,by decide,by decide⟩ : ℚ) (⟨51,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n788_0_0v (by simp) n788_0_0t8
private theorem n788_0_0j9 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨137,540,by decide,by decide⟩ : ℚ) (⟨51,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n788_0_0v (by simp) n788_0_0t9
private theorem n788_2_0j5 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨137,540,by decide,by decide⟩ : ℚ) (⟨1627,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n788_2_0v (by simp) n788_2_0t5
private theorem n788_2_1j5 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨1627,6400,by decide,by decide⟩ : ℚ) (⟨55,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n788_2_1v (by simp) n788_2_1t5
private theorem n788_1_0j5 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨137,540,by decide,by decide⟩ : ℚ) (⟨55,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n788_2_0j5 n788_2_1j5
private theorem n788_1_1j5 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨55,216,by decide,by decide⟩ : ℚ) (⟨51,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n788_1_1v (by simp) n788_1_1t5
private theorem n788_0_0j5 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨137,540,by decide,by decide⟩ : ℚ) (⟨51,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n788_1_0j5 n788_1_1j5
private theorem n788_0_0j4 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨137,540,by decide,by decide⟩ : ℚ) (⟨51,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion57.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue788_valid endpointValue789_valid endpointPass788_4
private theorem n788_0_0j10 : SpanFeatureComponent (atomOwner ⟨788,by decide⟩) 50 (⟨137,540,by decide,by decide⟩ : ℚ) (⟨51,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion278.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue788_valid endpointValue789_valid endpointPass788_10
theorem atomReplay788 : Numerics.SpanFeatureBounds (atomOwner ⟨788,by decide⟩) (atomSpan ⟨788,by decide⟩) (atomLeft ⟨788,by decide⟩) (atomRight ⟨788,by decide⟩) := by
  have hs : atomSpan ⟨788,by decide⟩ = 50 := by decide +kernel
  have hl : atomLeft ⟨788,by decide⟩ = (⟨137,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨788,by decide⟩ = (⟨51,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n788_0_0j0
  · exact n788_0_0j1
  · exact n788_0_0j2
  · exact n788_0_0j3
  · exact n788_0_0j4
  · exact n788_0_0j5
  · exact n788_0_0j6
  · exact n788_0_0j7
  · exact n788_0_0j8
  · exact n788_0_0j9
  · exact n788_0_0j10
private theorem n789_0_0j0 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨51,200,by decide,by decide⟩ : ℚ) (⟨13,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n789_0_0v (by simp) n789_0_0t0
private theorem n789_0_0j1 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨51,200,by decide,by decide⟩ : ℚ) (⟨13,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n789_0_0v (by simp) n789_0_0t1
private theorem n789_0_0j2 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨51,200,by decide,by decide⟩ : ℚ) (⟨13,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n789_0_0v (by simp) n789_0_0t2
private theorem n789_0_0j3 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨51,200,by decide,by decide⟩ : ℚ) (⟨13,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n789_0_0v (by simp) n789_0_0t3
private theorem n789_0_0j5 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨51,200,by decide,by decide⟩ : ℚ) (⟨13,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n789_0_0v (by simp) n789_0_0t5
private theorem n789_0_0j7 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨51,200,by decide,by decide⟩ : ℚ) (⟨13,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n789_0_0v (by simp) n789_0_0t7
private theorem n789_0_0j8 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨51,200,by decide,by decide⟩ : ℚ) (⟨13,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n789_0_0v (by simp) n789_0_0t8
private theorem n789_0_0j9 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨51,200,by decide,by decide⟩ : ℚ) (⟨13,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n789_0_0v (by simp) n789_0_0t9
private theorem n789_2_0j6 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨51,200,by decide,by decide⟩ : ℚ) (⟨1637,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes51) n789_2_0v (fun _ => activeSpan51) n789_2_0t6
private theorem n789_2_1j6 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨1637,6400,by decide,by decide⟩ : ℚ) (⟨103,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes51) n789_2_1v (fun _ => activeSpan51) n789_2_1t6
private theorem n789_1_0j6 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨51,200,by decide,by decide⟩ : ℚ) (⟨103,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n789_2_0j6 n789_2_1j6
private theorem n789_2_2j6 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨103,400,by decide,by decide⟩ : ℚ) (⟨1659,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes51) n789_2_2v (fun _ => activeSpan51) n789_2_2t6
private theorem n789_2_3j6 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨1659,6400,by decide,by decide⟩ : ℚ) (⟨13,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes51) n789_2_3v (fun _ => activeSpan51) n789_2_3t6
private theorem n789_1_1j6 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨103,400,by decide,by decide⟩ : ℚ) (⟨13,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n789_2_2j6 n789_2_3j6
private theorem n789_0_0j6 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨51,200,by decide,by decide⟩ : ℚ) (⟨13,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n789_1_0j6 n789_1_1j6
private theorem n789_0_0j4 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨51,200,by decide,by decide⟩ : ℚ) (⟨13,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion58.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue789_valid endpointValue790_valid endpointPass789_4
private theorem n789_0_0j10 : SpanFeatureComponent (atomOwner ⟨789,by decide⟩) 51 (⟨51,200,by decide,by decide⟩ : ℚ) (⟨13,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion279.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue789_valid endpointValue790_valid endpointPass789_10
theorem atomReplay789 : Numerics.SpanFeatureBounds (atomOwner ⟨789,by decide⟩) (atomSpan ⟨789,by decide⟩) (atomLeft ⟨789,by decide⟩) (atomRight ⟨789,by decide⟩) := by
  have hs : atomSpan ⟨789,by decide⟩ = 51 := by decide +kernel
  have hl : atomLeft ⟨789,by decide⟩ = (⟨51,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨789,by decide⟩ = (⟨13,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n789_0_0j0
  · exact n789_0_0j1
  · exact n789_0_0j2
  · exact n789_0_0j3
  · exact n789_0_0j4
  · exact n789_0_0j5
  · exact n789_0_0j6
  · exact n789_0_0j7
  · exact n789_0_0j8
  · exact n789_0_0j9
  · exact n789_0_0j10
private theorem n790_0_0j0 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨53,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n790_0_0v (by simp) n790_0_0t0
private theorem n790_0_0j1 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨53,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n790_0_0v (by simp) n790_0_0t1
private theorem n790_0_0j2 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨53,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n790_0_0v (by simp) n790_0_0t2
private theorem n790_0_0j3 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨53,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n790_0_0v (by simp) n790_0_0t3
private theorem n790_0_0j7 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨53,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n790_0_0v (by simp) n790_0_0t7
private theorem n790_0_0j8 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨53,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n790_0_0v (by simp) n790_0_0t8
private theorem n790_0_0j9 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨53,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n790_0_0v (by simp) n790_0_0t9
private theorem n790_2_0j6 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨1669,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes52) n790_2_0v (fun _ => activeSpan52) n790_2_0t6
private theorem n790_3_0j5 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨13323,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n790_3_0v (by simp) n790_3_0t5
private theorem n790_3_1j5 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13323,51200,by decide,by decide⟩ : ℚ) (⟨1669,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n790_3_1v (by simp) n790_3_1t5
private theorem n790_2_0j5 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨1669,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n790_3_0j5 n790_3_1j5
private theorem n790_2_1j5 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨1669,6400,by decide,by decide⟩ : ℚ) (⟨21,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n790_2_1v (by simp) n790_2_1t5
private theorem n790_2_1j6 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨1669,6400,by decide,by decide⟩ : ℚ) (⟨21,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes52) n790_2_1v (fun _ => activeSpan52) n790_2_1t6
private theorem n790_1_0j5 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨21,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n790_2_0j5 n790_2_1j5
private theorem n790_1_0j6 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨21,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n790_2_0j6 n790_2_1j6
private theorem n790_1_1j5 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨21,80,by decide,by decide⟩ : ℚ) (⟨53,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n790_1_1v (by simp) n790_1_1t5
private theorem n790_1_1j6 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨21,80,by decide,by decide⟩ : ℚ) (⟨53,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes52) n790_1_1v (fun _ => activeSpan52) n790_1_1t6
private theorem n790_0_0j5 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨53,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n790_1_0j5 n790_1_1j5
private theorem n790_0_0j6 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨53,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n790_1_0j6 n790_1_1j6
private theorem n790_0_0j4 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨53,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion59.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue790_valid endpointValue791_valid endpointPass790_4
private theorem n790_0_0j10 : SpanFeatureComponent (atomOwner ⟨790,by decide⟩) 52 (⟨13,50,by decide,by decide⟩ : ℚ) (⟨53,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion280.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue790_valid endpointValue791_valid endpointPass790_10
theorem atomReplay790 : Numerics.SpanFeatureBounds (atomOwner ⟨790,by decide⟩) (atomSpan ⟨790,by decide⟩) (atomLeft ⟨790,by decide⟩) (atomRight ⟨790,by decide⟩) := by
  have hs : atomSpan ⟨790,by decide⟩ = 52 := by decide +kernel
  have hl : atomLeft ⟨790,by decide⟩ = (⟨13,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨790,by decide⟩ = (⟨53,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n790_0_0j0
  · exact n790_0_0j1
  · exact n790_0_0j2
  · exact n790_0_0j3
  · exact n790_0_0j4
  · exact n790_0_0j5
  · exact n790_0_0j6
  · exact n790_0_0j7
  · exact n790_0_0j8
  · exact n790_0_0j9
  · exact n790_0_0j10
private theorem n791_0_0j0 : SpanFeatureComponent (atomOwner ⟨791,by decide⟩) 53 (⟨53,200,by decide,by decide⟩ : ℚ) (⟨719,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n791_0_0v (by simp) n791_0_0t0
private theorem n791_0_0j1 : SpanFeatureComponent (atomOwner ⟨791,by decide⟩) 53 (⟨53,200,by decide,by decide⟩ : ℚ) (⟨719,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n791_0_0v (by simp) n791_0_0t1
private theorem n791_0_0j2 : SpanFeatureComponent (atomOwner ⟨791,by decide⟩) 53 (⟨53,200,by decide,by decide⟩ : ℚ) (⟨719,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n791_0_0v (by simp) n791_0_0t2
private theorem n791_0_0j3 : SpanFeatureComponent (atomOwner ⟨791,by decide⟩) 53 (⟨53,200,by decide,by decide⟩ : ℚ) (⟨719,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n791_0_0v (by simp) n791_0_0t3
private theorem n791_0_0j5 : SpanFeatureComponent (atomOwner ⟨791,by decide⟩) 53 (⟨53,200,by decide,by decide⟩ : ℚ) (⟨719,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n791_0_0v (by simp) n791_0_0t5
private theorem n791_0_0j6 : SpanFeatureComponent (atomOwner ⟨791,by decide⟩) 53 (⟨53,200,by decide,by decide⟩ : ℚ) (⟨719,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes53) n791_0_0v (fun _ => activeSpan53) n791_0_0t6
private theorem n791_0_0j7 : SpanFeatureComponent (atomOwner ⟨791,by decide⟩) 53 (⟨53,200,by decide,by decide⟩ : ℚ) (⟨719,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n791_0_0v (by simp) n791_0_0t7
private theorem n791_0_0j8 : SpanFeatureComponent (atomOwner ⟨791,by decide⟩) 53 (⟨53,200,by decide,by decide⟩ : ℚ) (⟨719,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n791_0_0v (by simp) n791_0_0t8
private theorem n791_0_0j9 : SpanFeatureComponent (atomOwner ⟨791,by decide⟩) 53 (⟨53,200,by decide,by decide⟩ : ℚ) (⟨719,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n791_0_0v (by simp) n791_0_0t9
private theorem n791_0_0j4 : SpanFeatureComponent (atomOwner ⟨791,by decide⟩) 53 (⟨53,200,by decide,by decide⟩ : ℚ) (⟨719,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion60.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue791_valid endpointValue792_valid endpointPass791_4
private theorem n791_0_0j10 : SpanFeatureComponent (atomOwner ⟨791,by decide⟩) 53 (⟨53,200,by decide,by decide⟩ : ℚ) (⟨719,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion281.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue791_valid endpointValue792_valid endpointPass791_10
theorem atomReplay791 : Numerics.SpanFeatureBounds (atomOwner ⟨791,by decide⟩) (atomSpan ⟨791,by decide⟩) (atomLeft ⟨791,by decide⟩) (atomRight ⟨791,by decide⟩) := by
  have hs : atomSpan ⟨791,by decide⟩ = 53 := by decide +kernel
  have hl : atomLeft ⟨791,by decide⟩ = (⟨53,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨791,by decide⟩ = (⟨719,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n791_0_0j0
  · exact n791_0_0j1
  · exact n791_0_0j2
  · exact n791_0_0j3
  · exact n791_0_0j4
  · exact n791_0_0j5
  · exact n791_0_0j6
  · exact n791_0_0j7
  · exact n791_0_0j8
  · exact n791_0_0j9
  · exact n791_0_0j10
private theorem n792_0_0j0 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨27,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n792_0_0v (by simp) n792_0_0t0
private theorem n792_0_0j1 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨27,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n792_0_0v (by simp) n792_0_0t1
private theorem n792_0_0j2 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨27,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n792_0_0v (by simp) n792_0_0t2
private theorem n792_0_0j3 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨27,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n792_0_0v (by simp) n792_0_0t3
private theorem n792_0_0j7 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨27,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n792_0_0v (by simp) n792_0_0t7
private theorem n792_0_0j8 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨27,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n792_0_0v (by simp) n792_0_0t8
private theorem n792_0_0j9 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨27,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n792_0_0v (by simp) n792_0_0t9
private theorem n792_2_0j6 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨107,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes53) n792_2_0v (fun _ => activeSpan53) n792_2_0t6
private theorem n792_3_0j5 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨46117,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n792_3_0v (by simp) n792_3_0t5
private theorem n792_3_1j5 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨46117,172800,by decide,by decide⟩ : ℚ) (⟨107,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n792_3_1v (by simp) n792_3_1t5
private theorem n792_2_0j5 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨107,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n792_3_0j5 n792_3_1j5
private theorem n792_2_1j5 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨107,400,by decide,by decide⟩ : ℚ) (⟨1451,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n792_2_1v (by simp) n792_2_1t5
private theorem n792_2_1j6 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨107,400,by decide,by decide⟩ : ℚ) (⟨1451,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes53) n792_2_1v (fun _ => activeSpan53) n792_2_1t6
private theorem n792_1_0j5 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨1451,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n792_2_0j5 n792_2_1j5
private theorem n792_1_0j6 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨1451,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n792_2_0j6 n792_2_1j6
private theorem n792_1_1j5 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨1451,5400,by decide,by decide⟩ : ℚ) (⟨27,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n792_1_1v (by simp) n792_1_1t5
private theorem n792_2_2j6 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨1451,5400,by decide,by decide⟩ : ℚ) (⟨182,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes53) n792_2_2v (fun _ => activeSpan53) n792_2_2t6
private theorem n792_2_3j6 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨182,675,by decide,by decide⟩ : ℚ) (⟨27,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes53) n792_2_3v (fun _ => activeSpan53) n792_2_3t6
private theorem n792_1_1j6 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨1451,5400,by decide,by decide⟩ : ℚ) (⟨27,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n792_2_2j6 n792_2_3j6
private theorem n792_0_0j5 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨27,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n792_1_0j5 n792_1_1j5
private theorem n792_0_0j6 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨27,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n792_1_0j6 n792_1_1j6
private theorem n792_0_0j4 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨27,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion60.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue792_valid endpointValue793_valid endpointPass792_4
private theorem n792_0_0j10 : SpanFeatureComponent (atomOwner ⟨792,by decide⟩) 53 (⟨719,2700,by decide,by decide⟩ : ℚ) (⟨27,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion281.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue792_valid endpointValue793_valid endpointPass792_10
theorem atomReplay792 : Numerics.SpanFeatureBounds (atomOwner ⟨792,by decide⟩) (atomSpan ⟨792,by decide⟩) (atomLeft ⟨792,by decide⟩) (atomRight ⟨792,by decide⟩) := by
  have hs : atomSpan ⟨792,by decide⟩ = 53 := by decide +kernel
  have hl : atomLeft ⟨792,by decide⟩ = (⟨719,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨792,by decide⟩ = (⟨27,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n792_0_0j0
  · exact n792_0_0j1
  · exact n792_0_0j2
  · exact n792_0_0j3
  · exact n792_0_0j4
  · exact n792_0_0j5
  · exact n792_0_0j6
  · exact n792_0_0j7
  · exact n792_0_0j8
  · exact n792_0_0j9
  · exact n792_0_0j10
private theorem n793_0_0j0 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨739,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n793_0_0v (by simp) n793_0_0t0
private theorem n793_0_0j1 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨739,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n793_0_0v (by simp) n793_0_0t1
private theorem n793_0_0j2 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨739,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n793_0_0v (by simp) n793_0_0t2
private theorem n793_0_0j3 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨739,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n793_0_0v (by simp) n793_0_0t3
private theorem n793_0_0j7 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨739,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n793_0_0v (by simp) n793_0_0t7
private theorem n793_0_0j8 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨739,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n793_0_0v (by simp) n793_0_0t8
private theorem n793_0_0j9 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨739,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n793_0_0v (by simp) n793_0_0t9
private theorem n793_2_0j6 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨73,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes54) n793_2_0v (fun _ => activeSpan54) n793_2_0t6
private theorem n793_3_0j5 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨46673,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n793_3_0v (by simp) n793_3_0t5
private theorem n793_3_1j5 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨46673,172800,by decide,by decide⟩ : ℚ) (⟨73,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n793_3_1v (by simp) n793_3_1t5
private theorem n793_2_0j5 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨73,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n793_3_0j5 n793_3_1j5
private theorem n793_2_1j5 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨73,270,by decide,by decide⟩ : ℚ) (⟨293,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n793_2_1v (by simp) n793_2_1t5
private theorem n793_2_1j6 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨73,270,by decide,by decide⟩ : ℚ) (⟨293,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes54) n793_2_1v (fun _ => activeSpan54) n793_2_1t6
private theorem n793_1_0j5 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨293,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n793_2_0j5 n793_2_1j5
private theorem n793_1_0j6 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨293,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n793_2_0j6 n793_2_1j6
private theorem n793_1_1j5 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨293,1080,by decide,by decide⟩ : ℚ) (⟨739,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n793_1_1v (by simp) n793_1_1t5
private theorem n793_1_1j6 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨293,1080,by decide,by decide⟩ : ℚ) (⟨739,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes54) n793_1_1v (fun _ => activeSpan54) n793_1_1t6
private theorem n793_0_0j5 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨739,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n793_1_0j5 n793_1_1j5
private theorem n793_0_0j6 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨739,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n793_1_0j6 n793_1_1j6
private theorem n793_0_0j4 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨739,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion61.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue793_valid endpointValue794_valid endpointPass793_4
private theorem n793_0_0j10 : SpanFeatureComponent (atomOwner ⟨793,by decide⟩) 54 (⟨27,100,by decide,by decide⟩ : ℚ) (⟨739,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion282.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue793_valid endpointValue794_valid endpointPass793_10
theorem atomReplay793 : Numerics.SpanFeatureBounds (atomOwner ⟨793,by decide⟩) (atomSpan ⟨793,by decide⟩) (atomLeft ⟨793,by decide⟩) (atomRight ⟨793,by decide⟩) := by
  have hs : atomSpan ⟨793,by decide⟩ = 54 := by decide +kernel
  have hl : atomLeft ⟨793,by decide⟩ = (⟨27,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨793,by decide⟩ = (⟨739,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n793_0_0j0
  · exact n793_0_0j1
  · exact n793_0_0j2
  · exact n793_0_0j3
  · exact n793_0_0j4
  · exact n793_0_0j5
  · exact n793_0_0j6
  · exact n793_0_0j7
  · exact n793_0_0j8
  · exact n793_0_0j9
  · exact n793_0_0j10
private theorem n794_0_0j0 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨739,2700,by decide,by decide⟩ : ℚ) (⟨11,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n794_0_0v (by simp) n794_0_0t0
private theorem n794_0_0j1 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨739,2700,by decide,by decide⟩ : ℚ) (⟨11,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n794_0_0v (by simp) n794_0_0t1
private theorem n794_0_0j2 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨739,2700,by decide,by decide⟩ : ℚ) (⟨11,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n794_0_0v (by simp) n794_0_0t2
private theorem n794_0_0j3 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨739,2700,by decide,by decide⟩ : ℚ) (⟨11,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n794_0_0v (by simp) n794_0_0t3
private theorem n794_0_0j6 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨739,2700,by decide,by decide⟩ : ℚ) (⟨11,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes54) n794_0_0v (fun _ => activeSpan54) n794_0_0t6
private theorem n794_0_0j7 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨739,2700,by decide,by decide⟩ : ℚ) (⟨11,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n794_0_0v (by simp) n794_0_0t7
private theorem n794_0_0j8 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨739,2700,by decide,by decide⟩ : ℚ) (⟨11,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n794_0_0v (by simp) n794_0_0t8
private theorem n794_0_0j9 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨739,2700,by decide,by decide⟩ : ℚ) (⟨11,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n794_0_0v (by simp) n794_0_0t9
private theorem n794_2_0j5 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨739,2700,by decide,by decide⟩ : ℚ) (⟨351,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n794_2_0v (by simp) n794_2_0t5
private theorem n794_2_1j5 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨351,1280,by decide,by decide⟩ : ℚ) (⟨1483,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n794_2_1v (by simp) n794_2_1t5
private theorem n794_1_0j5 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨739,2700,by decide,by decide⟩ : ℚ) (⟨1483,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n794_2_0j5 n794_2_1j5
private theorem n794_1_1j5 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨1483,5400,by decide,by decide⟩ : ℚ) (⟨11,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n794_1_1v (by simp) n794_1_1t5
private theorem n794_0_0j5 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨739,2700,by decide,by decide⟩ : ℚ) (⟨11,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n794_1_0j5 n794_1_1j5
private theorem n794_0_0j4 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨739,2700,by decide,by decide⟩ : ℚ) (⟨11,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion61.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue794_valid endpointValue795_valid endpointPass794_4
private theorem n794_0_0j10 : SpanFeatureComponent (atomOwner ⟨794,by decide⟩) 54 (⟨739,2700,by decide,by decide⟩ : ℚ) (⟨11,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion282.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue794_valid endpointValue795_valid endpointPass794_10
theorem atomReplay794 : Numerics.SpanFeatureBounds (atomOwner ⟨794,by decide⟩) (atomSpan ⟨794,by decide⟩) (atomLeft ⟨794,by decide⟩) (atomRight ⟨794,by decide⟩) := by
  have hs : atomSpan ⟨794,by decide⟩ = 54 := by decide +kernel
  have hl : atomLeft ⟨794,by decide⟩ = (⟨739,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨794,by decide⟩ = (⟨11,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n794_0_0j0
  · exact n794_0_0j1
  · exact n794_0_0j2
  · exact n794_0_0j3
  · exact n794_0_0j4
  · exact n794_0_0j5
  · exact n794_0_0j6
  · exact n794_0_0j7
  · exact n794_0_0j8
  · exact n794_0_0j9
  · exact n794_0_0j10
private theorem n795_0_0j0 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨11,40,by decide,by decide⟩ : ℚ) (⟨7,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n795_0_0v (by simp) n795_0_0t0
private theorem n795_0_0j1 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨11,40,by decide,by decide⟩ : ℚ) (⟨7,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n795_0_0v (by simp) n795_0_0t1
private theorem n795_0_0j2 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨11,40,by decide,by decide⟩ : ℚ) (⟨7,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n795_0_0v (by simp) n795_0_0t2
private theorem n795_0_0j3 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨11,40,by decide,by decide⟩ : ℚ) (⟨7,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n795_0_0v (by simp) n795_0_0t3
private theorem n795_0_0j5 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨11,40,by decide,by decide⟩ : ℚ) (⟨7,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n795_0_0v (by simp) n795_0_0t5
private theorem n795_0_0j7 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨11,40,by decide,by decide⟩ : ℚ) (⟨7,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n795_0_0v (by simp) n795_0_0t7
private theorem n795_0_0j8 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨11,40,by decide,by decide⟩ : ℚ) (⟨7,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n795_0_0v (by simp) n795_0_0t8
private theorem n795_0_0j9 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨11,40,by decide,by decide⟩ : ℚ) (⟨7,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n795_0_0v (by simp) n795_0_0t9
private theorem n795_1_0j6 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨11,40,by decide,by decide⟩ : ℚ) (⟨111,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes55) n795_1_0v (fun _ => activeSpan55) n795_1_0t6
private theorem n795_2_2j6 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨111,400,by decide,by decide⟩ : ℚ) (⟨1787,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes55) n795_2_2v (fun _ => activeSpan55) n795_2_2t6
private theorem n795_2_3j6 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨1787,6400,by decide,by decide⟩ : ℚ) (⟨7,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes55) n795_2_3v (fun _ => activeSpan55) n795_2_3t6
private theorem n795_1_1j6 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨111,400,by decide,by decide⟩ : ℚ) (⟨7,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n795_2_2j6 n795_2_3j6
private theorem n795_0_0j6 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨11,40,by decide,by decide⟩ : ℚ) (⟨7,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n795_1_0j6 n795_1_1j6
private theorem n795_0_0j4 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨11,40,by decide,by decide⟩ : ℚ) (⟨7,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion62.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue795_valid endpointValue796_valid endpointPass795_4
private theorem n795_0_0j10 : SpanFeatureComponent (atomOwner ⟨795,by decide⟩) 55 (⟨11,40,by decide,by decide⟩ : ℚ) (⟨7,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion283.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue795_valid endpointValue796_valid endpointPass795_10
theorem atomReplay795 : Numerics.SpanFeatureBounds (atomOwner ⟨795,by decide⟩) (atomSpan ⟨795,by decide⟩) (atomLeft ⟨795,by decide⟩) (atomRight ⟨795,by decide⟩) := by
  have hs : atomSpan ⟨795,by decide⟩ = 55 := by decide +kernel
  have hl : atomLeft ⟨795,by decide⟩ = (⟨11,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨795,by decide⟩ = (⟨7,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n795_0_0j0
  · exact n795_0_0j1
  · exact n795_0_0j2
  · exact n795_0_0j3
  · exact n795_0_0j4
  · exact n795_0_0j5
  · exact n795_0_0j6
  · exact n795_0_0j7
  · exact n795_0_0j8
  · exact n795_0_0j9
  · exact n795_0_0j10
private theorem n796_0_0j0 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_0_0v (by simp) n796_0_0t0
private theorem n796_0_0j1 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_0_0v (by simp) n796_0_0t1
private theorem n796_0_0j2 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_0_0v (by simp) n796_0_0t2
private theorem n796_0_0j3 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_0_0v (by simp) n796_0_0t3
private theorem n796_0_0j7 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_0_0v (by simp) n796_0_0t7
private theorem n796_0_0j8 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_0_0v (by simp) n796_0_0t8
private theorem n796_0_0j9 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_0_0v (by simp) n796_0_0t9
private theorem n796_3_0j5 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨14347,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_3_0v (by simp) n796_3_0t5
private theorem n796_3_0j6 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨14347,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes56) n796_3_0v (fun _ => activeSpan56) n796_3_0t6
private theorem n796_5_0j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨917551,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_5_0v (by simp) n796_5_0t10
private theorem n796_6_2j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨917551,3276800,by decide,by decide⟩ : ℚ) (⟨7340869,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_6_2v (by simp) n796_6_2t10
private theorem n796_6_3j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7340869,26214400,by decide,by decide⟩ : ℚ) (⟨114711,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_6_3v (by simp) n796_6_3t10
private theorem n796_5_1j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨917551,3276800,by decide,by decide⟩ : ℚ) (⟨114711,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_2j10 n796_6_3j10
private theorem n796_4_0j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨114711,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_0j10 n796_5_1j10
private theorem n796_6_4j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨114711,409600,by decide,by decide⟩ : ℚ) (⟨7342307,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_6_4v (by simp) n796_6_4t10
private theorem n796_7_10j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7342307,26214400,by decide,by decide⟩ : ℚ) (⟨58742157,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_10v (by simp) n796_7_10t10
private theorem n796_7_11j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58742157,209715200,by decide,by decide⟩ : ℚ) (⟨917909,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_11v (by simp) n796_7_11t10
private theorem n796_6_5j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7342307,26214400,by decide,by decide⟩ : ℚ) (⟨917909,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_10j10 n796_7_11j10
private theorem n796_5_2j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨114711,409600,by decide,by decide⟩ : ℚ) (⟨917909,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_4j10 n796_6_5j10
private theorem n796_7_12j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨917909,3276800,by decide,by decide⟩ : ℚ) (⟨58750507,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_12v (by simp) n796_7_12t10
private theorem n796_7_13j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58750507,209715200,by decide,by decide⟩ : ℚ) (⟨7344393,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_13v (by simp) n796_7_13t10
private theorem n796_6_6j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨917909,3276800,by decide,by decide⟩ : ℚ) (⟨7344393,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_12j10 n796_7_13j10
private theorem n796_7_14j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7344393,26214400,by decide,by decide⟩ : ℚ) (⟨58760081,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_14v (by simp) n796_7_14t10
private theorem n796_7_15j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58760081,209715200,by decide,by decide⟩ : ℚ) (⟨14347,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_15v (by simp) n796_7_15t10
private theorem n796_6_7j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7344393,26214400,by decide,by decide⟩ : ℚ) (⟨14347,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_14j10 n796_7_15j10
private theorem n796_5_3j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨917909,3276800,by decide,by decide⟩ : ℚ) (⟨14347,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_6j10 n796_6_7j10
private theorem n796_4_1j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨114711,409600,by decide,by decide⟩ : ℚ) (⟨14347,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_2j10 n796_5_3j10
private theorem n796_3_0j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨14347,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_4_0j10 n796_4_1j10
private theorem n796_3_1j5 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14347,51200,by decide,by decide⟩ : ℚ) (⟨1797,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_3_1v (by simp) n796_3_1t5
private theorem n796_3_1j6 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14347,51200,by decide,by decide⟩ : ℚ) (⟨1797,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes56) n796_3_1v (fun _ => activeSpan56) n796_3_1t6
private theorem n796_7_16j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14347,51200,by decide,by decide⟩ : ℚ) (⟨58770831,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_16v (by simp) n796_7_16t10
private theorem n796_7_17j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58770831,209715200,by decide,by decide⟩ : ℚ) (⟨7347079,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_17v (by simp) n796_7_17t10
private theorem n796_6_8j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14347,51200,by decide,by decide⟩ : ℚ) (⟨7347079,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_16j10 n796_7_17j10
private theorem n796_7_18j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7347079,26214400,by decide,by decide⟩ : ℚ) (⟨58782709,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_18v (by simp) n796_7_18t10
private theorem n796_8_38j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58782709,209715200,by decide,by decide⟩ : ℚ) (⟨470286793,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_38v (by simp) n796_8_38t10
private theorem n796_8_39j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨470286793,1677721600,by decide,by decide⟩ : ℚ) (⟨918579,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_39v (by simp) n796_8_39t10
private theorem n796_7_19j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58782709,209715200,by decide,by decide⟩ : ℚ) (⟨918579,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_38j10 n796_8_39j10
private theorem n796_6_9j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7347079,26214400,by decide,by decide⟩ : ℚ) (⟨918579,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_18j10 n796_7_19j10
private theorem n796_5_4j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14347,51200,by decide,by decide⟩ : ℚ) (⟨918579,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_8j10 n796_6_9j10
private theorem n796_8_40j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨918579,3276800,by decide,by decide⟩ : ℚ) (⟨470338631,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_40v (by simp) n796_8_40t10
private theorem n796_8_41j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨470338631,1677721600,by decide,by decide⟩ : ℚ) (⟨58795667,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_41v (by simp) n796_8_41t10
private theorem n796_7_20j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨918579,3276800,by decide,by decide⟩ : ℚ) (⟨58795667,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_40j10 n796_8_41j10
private theorem n796_8_42j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58795667,209715200,by decide,by decide⟩ : ℚ) (⟨470392557,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_42v (by simp) n796_8_42t10
private theorem n796_8_43j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨470392557,1677721600,by decide,by decide⟩ : ℚ) (⟨7350317,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_43v (by simp) n796_8_43t10
private theorem n796_7_21j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58795667,209715200,by decide,by decide⟩ : ℚ) (⟨7350317,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_42j10 n796_8_43j10
private theorem n796_6_10j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨918579,3276800,by decide,by decide⟩ : ℚ) (⟨7350317,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_20j10 n796_7_21j10
private theorem n796_8_44j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7350317,26214400,by decide,by decide⟩ : ℚ) (⟨470448523,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_44v (by simp) n796_8_44t10
private theorem n796_8_45j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨470448523,1677721600,by decide,by decide⟩ : ℚ) (⟨58809657,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_45v (by simp) n796_8_45t10
private theorem n796_7_22j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7350317,26214400,by decide,by decide⟩ : ℚ) (⟨58809657,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_44j10 n796_8_45j10
private theorem n796_8_46j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58809657,209715200,by decide,by decide⟩ : ℚ) (⟨470506481,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_46v (by simp) n796_8_46t10
private theorem n796_8_47j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨470506481,1677721600,by decide,by decide⟩ : ℚ) (⟨114877,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_47v (by simp) n796_8_47t10
private theorem n796_7_23j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58809657,209715200,by decide,by decide⟩ : ℚ) (⟨114877,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_46j10 n796_8_47j10
private theorem n796_6_11j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7350317,26214400,by decide,by decide⟩ : ℚ) (⟨114877,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_22j10 n796_7_23j10
private theorem n796_5_5j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨918579,3276800,by decide,by decide⟩ : ℚ) (⟨114877,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_10j10 n796_6_11j10
private theorem n796_4_2j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14347,51200,by decide,by decide⟩ : ℚ) (⟨114877,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_4j10 n796_5_5j10
private theorem n796_8_48j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨114877,409600,by decide,by decide⟩ : ℚ) (⟨470566383,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_48v (by simp) n796_8_48t10
private theorem n796_8_49j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨470566383,1677721600,by decide,by decide⟩ : ℚ) (⟨58824631,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_49v (by simp) n796_8_49t10
private theorem n796_7_24j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨114877,409600,by decide,by decide⟩ : ℚ) (⟨58824631,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_48j10 n796_8_49j10
private theorem n796_8_50j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58824631,209715200,by decide,by decide⟩ : ℚ) (⟨470628181,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_50v (by simp) n796_8_50t10
private theorem n796_8_51j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨470628181,1677721600,by decide,by decide⟩ : ℚ) (⟨7354059,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_51v (by simp) n796_8_51t10
private theorem n796_7_25j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58824631,209715200,by decide,by decide⟩ : ℚ) (⟨7354059,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_50j10 n796_8_51j10
private theorem n796_6_12j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨114877,409600,by decide,by decide⟩ : ℚ) (⟨7354059,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_24j10 n796_7_25j10
private theorem n796_8_52j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7354059,26214400,by decide,by decide⟩ : ℚ) (⟨470691827,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_52v (by simp) n796_8_52t10
private theorem n796_8_53j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨470691827,1677721600,by decide,by decide⟩ : ℚ) (⟨58840541,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_53v (by simp) n796_8_53t10
private theorem n796_7_26j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7354059,26214400,by decide,by decide⟩ : ℚ) (⟨58840541,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_52j10 n796_8_53j10
private theorem n796_8_54j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58840541,209715200,by decide,by decide⟩ : ℚ) (⟨470757273,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_54v (by simp) n796_8_54t10
private theorem n796_8_55j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨470757273,1677721600,by decide,by decide⟩ : ℚ) (⟨919513,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_55v (by simp) n796_8_55t10
private theorem n796_7_27j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58840541,209715200,by decide,by decide⟩ : ℚ) (⟨919513,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_54j10 n796_8_55j10
private theorem n796_6_13j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7354059,26214400,by decide,by decide⟩ : ℚ) (⟨919513,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_26j10 n796_7_27j10
private theorem n796_5_6j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨114877,409600,by decide,by decide⟩ : ℚ) (⟨919513,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_12j10 n796_6_13j10
private theorem n796_8_56j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨919513,3276800,by decide,by decide⟩ : ℚ) (⟨470824471,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_56v (by simp) n796_8_56t10
private theorem n796_8_57j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨470824471,1677721600,by decide,by decide⟩ : ℚ) (⟨58857339,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_57v (by simp) n796_8_57t10
private theorem n796_7_28j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨919513,3276800,by decide,by decide⟩ : ℚ) (⟨58857339,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_56j10 n796_8_57j10
private theorem n796_8_58j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58857339,209715200,by decide,by decide⟩ : ℚ) (⟨470893373,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_58v (by simp) n796_8_58t10
private theorem n796_8_59j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨470893373,1677721600,by decide,by decide⟩ : ℚ) (⟨7358257,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_59v (by simp) n796_8_59t10
private theorem n796_7_29j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58857339,209715200,by decide,by decide⟩ : ℚ) (⟨7358257,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_58j10 n796_8_59j10
private theorem n796_6_14j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨919513,3276800,by decide,by decide⟩ : ℚ) (⟨7358257,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_28j10 n796_7_29j10
private theorem n796_8_60j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7358257,26214400,by decide,by decide⟩ : ℚ) (⟨470963931,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_60v (by simp) n796_8_60t10
private theorem n796_9_122j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨470963931,1677721600,by decide,by decide⟩ : ℚ) (⟨24836617,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_122v (by simp) n796_9_122t10
private theorem n796_9_123j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨24836617,88473600,by decide,by decide⟩ : ℚ) (⟨58874977,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_123v (by simp) n796_9_123t10
private theorem n796_8_61j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨470963931,1677721600,by decide,by decide⟩ : ℚ) (⟨58874977,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_122j10 n796_9_123j10
private theorem n796_7_30j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7358257,26214400,by decide,by decide⟩ : ℚ) (⟨58874977,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_60j10 n796_8_61j10
private theorem n796_9_124j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58874977,209715200,by decide,by decide⟩ : ℚ) (⟨12717320381,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_124v (by simp) n796_9_124t10
private theorem n796_9_125j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12717320381,45298483200,by decide,by decide⟩ : ℚ) (⟨471036097,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_125v (by simp) n796_9_125t10
private theorem n796_8_62j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58874977,209715200,by decide,by decide⟩ : ℚ) (⟨471036097,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_124j10 n796_9_125j10
private theorem n796_9_126j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471036097,1677721600,by decide,by decide⟩ : ℚ) (⟨1589787937,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_126v (by simp) n796_9_126t10
private theorem n796_9_127j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1589787937,5662310400,by decide,by decide⟩ : ℚ) (⟨1797,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_127v (by simp) n796_9_127t10
private theorem n796_8_63j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471036097,1677721600,by decide,by decide⟩ : ℚ) (⟨1797,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_126j10 n796_9_127j10
private theorem n796_7_31j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58874977,209715200,by decide,by decide⟩ : ℚ) (⟨1797,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_62j10 n796_8_63j10
private theorem n796_6_15j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7358257,26214400,by decide,by decide⟩ : ℚ) (⟨1797,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_30j10 n796_7_31j10
private theorem n796_5_7j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨919513,3276800,by decide,by decide⟩ : ℚ) (⟨1797,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_14j10 n796_6_15j10
private theorem n796_4_3j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨114877,409600,by decide,by decide⟩ : ℚ) (⟨1797,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_6j10 n796_5_7j10
private theorem n796_3_1j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14347,51200,by decide,by decide⟩ : ℚ) (⟨1797,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_4_2j10 n796_4_3j10
private theorem n796_2_0j5 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨1797,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n796_3_0j5 n796_3_1j5
private theorem n796_2_0j6 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨1797,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n796_3_0j6 n796_3_1j6
private theorem n796_2_0j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨1797,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_3_0j10 n796_3_1j10
private theorem n796_2_1j5 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1797,6400,by decide,by decide⟩ : ℚ) (⟨113,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_2_1v (by simp) n796_2_1t5
private theorem n796_2_1j6 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1797,6400,by decide,by decide⟩ : ℚ) (⟨113,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes56) n796_2_1v (fun _ => activeSpan56) n796_2_1t6
private theorem n796_9_128j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1797,6400,by decide,by decide⟩ : ℚ) (⟨12719297087,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_128v (by simp) n796_9_128t10
private theorem n796_9_129j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12719297087,45298483200,by decide,by decide⟩ : ℚ) (⟨471109823,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_129v (by simp) n796_9_129t10
private theorem n796_8_64j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1797,6400,by decide,by decide⟩ : ℚ) (⟨471109823,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_128j10 n796_9_129j10
private theorem n796_9_130j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471109823,1677721600,by decide,by decide⟩ : ℚ) (⟨198754703,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_130v (by simp) n796_9_130t10
private theorem n796_9_131j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨198754703,707788800,by decide,by decide⟩ : ℚ) (⟨58893407,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_131v (by simp) n796_9_131t10
private theorem n796_8_65j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471109823,1677721600,by decide,by decide⟩ : ℚ) (⟨58893407,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_130j10 n796_9_131j10
private theorem n796_7_32j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1797,6400,by decide,by decide⟩ : ℚ) (⟨58893407,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_64j10 n796_8_65j10
private theorem n796_9_132j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58893407,209715200,by decide,by decide⟩ : ℚ) (⟨12721315049,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_132v (by simp) n796_9_132t10
private theorem n796_9_133j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12721315049,45298483200,by decide,by decide⟩ : ℚ) (⟨471185061,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_133v (by simp) n796_9_133t10
private theorem n796_8_66j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58893407,209715200,by decide,by decide⟩ : ℚ) (⟨471185061,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_132j10 n796_9_133j10
private theorem n796_9_134j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471185061,1677721600,by decide,by decide⟩ : ℚ) (⟨1590292387,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_134v (by simp) n796_9_134t10
private theorem n796_9_135j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1590292387,5662310400,by decide,by decide⟩ : ℚ) (⟨7362863,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_135v (by simp) n796_9_135t10
private theorem n796_8_67j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471185061,1677721600,by decide,by decide⟩ : ℚ) (⟨7362863,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_134j10 n796_9_135j10
private theorem n796_7_33j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58893407,209715200,by decide,by decide⟩ : ℚ) (⟨7362863,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_66j10 n796_8_67j10
private theorem n796_6_16j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1797,6400,by decide,by decide⟩ : ℚ) (⟨7362863,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_32j10 n796_7_33j10
private theorem n796_9_136j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7362863,26214400,by decide,by decide⟩ : ℚ) (⟨12723372971,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_136v (by simp) n796_9_136t10
private theorem n796_9_137j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12723372971,45298483200,by decide,by decide⟩ : ℚ) (⟨471261763,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_137v (by simp) n796_9_137t10
private theorem n796_8_68j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7362863,26214400,by decide,by decide⟩ : ℚ) (⟨471261763,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_136j10 n796_9_137j10
private theorem n796_9_138j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471261763,1677721600,by decide,by decide⟩ : ℚ) (⟨3106547,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_138v (by simp) n796_9_138t10
private theorem n796_9_139j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨3106547,11059200,by decide,by decide⟩ : ℚ) (⟨58912581,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_139v (by simp) n796_9_139t10
private theorem n796_8_69j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471261763,1677721600,by decide,by decide⟩ : ℚ) (⟨58912581,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_138j10 n796_9_139j10
private theorem n796_7_34j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7362863,26214400,by decide,by decide⟩ : ℚ) (⟨58912581,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_68j10 n796_8_69j10
private theorem n796_9_140j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58912581,209715200,by decide,by decide⟩ : ℚ) (⟨12725469557,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_140v (by simp) n796_9_140t10
private theorem n796_9_141j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12725469557,45298483200,by decide,by decide⟩ : ℚ) (⟨471339881,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_141v (by simp) n796_9_141t10
private theorem n796_8_70j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58912581,209715200,by decide,by decide⟩ : ℚ) (⟨471339881,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_140j10 n796_9_141j10
private theorem n796_9_142j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471339881,1677721600,by decide,by decide⟩ : ℚ) (⟨1590816493,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_142v (by simp) n796_9_142t10
private theorem n796_9_143j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1590816493,5662310400,by decide,by decide⟩ : ℚ) (⟨920663,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_143v (by simp) n796_9_143t10
private theorem n796_8_71j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471339881,1677721600,by decide,by decide⟩ : ℚ) (⟨920663,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_142j10 n796_9_143j10
private theorem n796_7_35j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58912581,209715200,by decide,by decide⟩ : ℚ) (⟨920663,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_70j10 n796_8_71j10
private theorem n796_6_17j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7362863,26214400,by decide,by decide⟩ : ℚ) (⟨920663,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_34j10 n796_7_35j10
private theorem n796_5_8j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1797,6400,by decide,by decide⟩ : ℚ) (⟨920663,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_16j10 n796_6_17j10
private theorem n796_9_144j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨920663,3276800,by decide,by decide⟩ : ℚ) (⟨12727603511,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_144v (by simp) n796_9_144t10
private theorem n796_9_145j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12727603511,45298483200,by decide,by decide⟩ : ℚ) (⟨471419367,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_145v (by simp) n796_9_145t10
private theorem n796_8_72j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨920663,3276800,by decide,by decide⟩ : ℚ) (⟨471419367,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_144j10 n796_9_145j10
private theorem n796_9_146j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471419367,1677721600,by decide,by decide⟩ : ℚ) (⟨198885689,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_146v (by simp) n796_9_146t10
private theorem n796_9_147j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨198885689,707788800,by decide,by decide⟩ : ℚ) (⟨58932451,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_147v (by simp) n796_9_147t10
private theorem n796_8_73j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471419367,1677721600,by decide,by decide⟩ : ℚ) (⟨58932451,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_146j10 n796_9_147j10
private theorem n796_7_36j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨920663,3276800,by decide,by decide⟩ : ℚ) (⟨58932451,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_72j10 n796_8_73j10
private theorem n796_9_148j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58932451,209715200,by decide,by decide⟩ : ℚ) (⟨12729773537,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_148v (by simp) n796_9_148t10
private theorem n796_9_149j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12729773537,45298483200,by decide,by decide⟩ : ℚ) (⟨471500173,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_149v (by simp) n796_9_149t10
private theorem n796_8_74j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58932451,209715200,by decide,by decide⟩ : ℚ) (⟨471500173,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_148j10 n796_9_149j10
private theorem n796_9_150j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471500173,1677721600,by decide,by decide⟩ : ℚ) (⟨1591358959,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_150v (by simp) n796_9_150t10
private theorem n796_10_302j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1591358959,5662310400,by decide,by decide⟩ : ℚ) (⟨12731239621,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_302v (by simp) n796_10_302t10
private theorem n796_10_303j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12731239621,45298483200,by decide,by decide⟩ : ℚ) (⟨7367829,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_303v (by simp) n796_10_303t10
private theorem n796_9_151j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1591358959,5662310400,by decide,by decide⟩ : ℚ) (⟨7367829,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_302j10 n796_10_303j10
private theorem n796_8_75j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471500173,1677721600,by decide,by decide⟩ : ℚ) (⟨7367829,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_150j10 n796_9_151j10
private theorem n796_7_37j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58932451,209715200,by decide,by decide⟩ : ℚ) (⟨7367829,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_74j10 n796_8_75j10
private theorem n796_6_18j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨920663,3276800,by decide,by decide⟩ : ℚ) (⟨7367829,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_36j10 n796_7_37j10
private theorem n796_9_152j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7367829,26214400,by decide,by decide⟩ : ℚ) (⟨12731978339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_152v (by simp) n796_9_152t10
private theorem n796_10_306j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12731978339,45298483200,by decide,by decide⟩ : ℚ) (⟨1591543637,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_306v (by simp) n796_10_306t10
private theorem n796_10_307j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1591543637,5662310400,by decide,by decide⟩ : ℚ) (⟨471582251,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_307v (by simp) n796_10_307t10
private theorem n796_9_153j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12731978339,45298483200,by decide,by decide⟩ : ℚ) (⟨471582251,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_306j10 n796_10_307j10
private theorem n796_8_76j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7367829,26214400,by decide,by decide⟩ : ℚ) (⟨471582251,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_152j10 n796_9_153j10
private theorem n796_9_154j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471582251,1677721600,by decide,by decide⟩ : ℚ) (⟨24869323,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_154v (by simp) n796_9_154t10
private theorem n796_10_310j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨24869323,88473600,by decide,by decide⟩ : ℚ) (⟨12733466887,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_310v (by simp) n796_10_310t10
private theorem n796_10_311j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12733466887,45298483200,by decide,by decide⟩ : ℚ) (⟨58952969,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_311v (by simp) n796_10_311t10
private theorem n796_9_155j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨24869323,88473600,by decide,by decide⟩ : ℚ) (⟨58952969,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_310j10 n796_10_311j10
private theorem n796_8_77j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471582251,1677721600,by decide,by decide⟩ : ℚ) (⟨58952969,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_154j10 n796_9_155j10
private theorem n796_7_38j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7367829,26214400,by decide,by decide⟩ : ℚ) (⟨58952969,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_76j10 n796_8_77j10
private theorem n796_9_156j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58952969,209715200,by decide,by decide⟩ : ℚ) (⟨12734216621,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_156v (by simp) n796_9_156t10
private theorem n796_10_314j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12734216621,45298483200,by decide,by decide⟩ : ℚ) (⟨198978013,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_314v (by simp) n796_10_314t10
private theorem n796_10_315j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨198978013,707788800,by decide,by decide⟩ : ℚ) (⟨471665553,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_315v (by simp) n796_10_315t10
private theorem n796_9_157j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12734216621,45298483200,by decide,by decide⟩ : ℚ) (⟨471665553,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_314j10 n796_10_315j10
private theorem n796_8_78j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58952969,209715200,by decide,by decide⟩ : ℚ) (⟨471665553,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_156j10 n796_9_157j10
private theorem n796_9_158j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471665553,1677721600,by decide,by decide⟩ : ℚ) (⟨1591918489,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_158v (by simp) n796_9_158t10
private theorem n796_10_318j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1591918489,5662310400,by decide,by decide⟩ : ℚ) (⟨12735726769,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_318v (by simp) n796_10_318t10
private theorem n796_10_319j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12735726769,45298483200,by decide,by decide⟩ : ℚ) (⟨115163,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_319v (by simp) n796_10_319t10
private theorem n796_9_159j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1591918489,5662310400,by decide,by decide⟩ : ℚ) (⟨115163,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_318j10 n796_10_319j10
private theorem n796_8_79j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471665553,1677721600,by decide,by decide⟩ : ℚ) (⟨115163,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_158j10 n796_9_159j10
private theorem n796_7_39j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58952969,209715200,by decide,by decide⟩ : ℚ) (⟨115163,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_78j10 n796_8_79j10
private theorem n796_6_19j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7367829,26214400,by decide,by decide⟩ : ℚ) (⟨115163,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_38j10 n796_7_39j10
private theorem n796_5_9j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨920663,3276800,by decide,by decide⟩ : ℚ) (⟨115163,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_18j10 n796_6_19j10
private theorem n796_4_4j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1797,6400,by decide,by decide⟩ : ℚ) (⟨115163,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_8j10 n796_5_9j10
private theorem n796_9_160j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115163,409600,by decide,by decide⟩ : ℚ) (⟨12736487087,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_160v (by simp) n796_9_160t10
private theorem n796_10_322j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12736487087,45298483200,by decide,by decide⟩ : ℚ) (⟨1592108567,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_322v (by simp) n796_10_322t10
private theorem n796_10_323j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1592108567,5662310400,by decide,by decide⟩ : ℚ) (⟨471750031,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_323v (by simp) n796_10_323t10
private theorem n796_9_161j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12736487087,45298483200,by decide,by decide⟩ : ℚ) (⟨471750031,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_322j10 n796_10_323j10
private theorem n796_8_80j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115163,409600,by decide,by decide⟩ : ℚ) (⟨471750031,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_160j10 n796_9_161j10
private theorem n796_9_162j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471750031,1677721600,by decide,by decide⟩ : ℚ) (⟨199025531,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_162v (by simp) n796_9_162t10
private theorem n796_10_326j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199025531,707788800,by decide,by decide⟩ : ℚ) (⟨12738017971,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_326v (by simp) n796_10_326t10
private theorem n796_10_327j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12738017971,45298483200,by decide,by decide⟩ : ℚ) (⟨58974087,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_327v (by simp) n796_10_327t10
private theorem n796_9_163j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199025531,707788800,by decide,by decide⟩ : ℚ) (⟨58974087,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_326j10 n796_10_327j10
private theorem n796_8_81j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471750031,1677721600,by decide,by decide⟩ : ℚ) (⟨58974087,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_162j10 n796_9_163j10
private theorem n796_7_40j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115163,409600,by decide,by decide⟩ : ℚ) (⟨58974087,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_80j10 n796_8_81j10
private theorem n796_9_164j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58974087,209715200,by decide,by decide⟩ : ℚ) (⟨12738788441,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_164v (by simp) n796_9_164t10
private theorem n796_10_330j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12738788441,45298483200,by decide,by decide⟩ : ℚ) (⟨24881201,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_330v (by simp) n796_10_330t10
private theorem n796_10_331j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨24881201,88473600,by decide,by decide⟩ : ℚ) (⟨471835637,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_331v (by simp) n796_10_331t10
private theorem n796_9_165j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12738788441,45298483200,by decide,by decide⟩ : ℚ) (⟨471835637,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_330j10 n796_10_331j10
private theorem n796_8_82j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58974087,209715200,by decide,by decide⟩ : ℚ) (⟨471835637,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_164j10 n796_9_165j10
private theorem n796_9_166j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471835637,1677721600,by decide,by decide⟩ : ℚ) (⟨1592493787,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_166v (by simp) n796_9_166t10
private theorem n796_10_334j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1592493787,5662310400,by decide,by decide⟩ : ℚ) (⟨12740339197,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_334v (by simp) n796_10_334t10
private theorem n796_10_335j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12740339197,45298483200,by decide,by decide⟩ : ℚ) (⟨7373107,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_335v (by simp) n796_10_335t10
private theorem n796_9_167j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1592493787,5662310400,by decide,by decide⟩ : ℚ) (⟨7373107,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_334j10 n796_10_335j10
private theorem n796_8_83j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471835637,1677721600,by decide,by decide⟩ : ℚ) (⟨7373107,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_166j10 n796_9_167j10
private theorem n796_7_41j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58974087,209715200,by decide,by decide⟩ : ℚ) (⟨7373107,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_82j10 n796_8_83j10
private theorem n796_6_20j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115163,409600,by decide,by decide⟩ : ℚ) (⟨7373107,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_40j10 n796_7_41j10
private theorem n796_9_168j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7373107,26214400,by decide,by decide⟩ : ℚ) (⟨12741119387,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_168v (by simp) n796_9_168t10
private theorem n796_10_338j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12741119387,45298483200,by decide,by decide⟩ : ℚ) (⟨1592688833,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_338v (by simp) n796_10_338t10
private theorem n796_10_339j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1592688833,5662310400,by decide,by decide⟩ : ℚ) (⟨471922323,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_339v (by simp) n796_10_339t10
private theorem n796_9_169j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12741119387,45298483200,by decide,by decide⟩ : ℚ) (⟨471922323,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_338j10 n796_10_339j10
private theorem n796_8_84j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7373107,26214400,by decide,by decide⟩ : ℚ) (⟨471922323,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_168j10 n796_9_169j10
private theorem n796_9_170j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471922323,1677721600,by decide,by decide⟩ : ℚ) (⟨1519,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_170v (by simp) n796_9_170t10
private theorem n796_10_342j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1519,5400,by decide,by decide⟩ : ℚ) (⟨12742689151,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_342v (by simp) n796_10_342t10
private theorem n796_10_343j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12742689151,45298483200,by decide,by decide⟩ : ℚ) (⟨58995757,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_343v (by simp) n796_10_343t10
private theorem n796_9_171j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1519,5400,by decide,by decide⟩ : ℚ) (⟨58995757,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_342j10 n796_10_343j10
private theorem n796_8_85j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨471922323,1677721600,by decide,by decide⟩ : ℚ) (⟨58995757,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_170j10 n796_9_171j10
private theorem n796_7_42j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7373107,26214400,by decide,by decide⟩ : ℚ) (⟨58995757,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_84j10 n796_8_85j10
private theorem n796_9_172j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58995757,209715200,by decide,by decide⟩ : ℚ) (⟨12743478629,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_172v (by simp) n796_9_172t10
private theorem n796_10_346j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12743478629,45298483200,by decide,by decide⟩ : ℚ) (⟨199123039,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_346v (by simp) n796_10_346t10
private theorem n796_10_347j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199123039,707788800,by decide,by decide⟩ : ℚ) (⟨472010041,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_347v (by simp) n796_10_347t10
private theorem n796_9_173j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12743478629,45298483200,by decide,by decide⟩ : ℚ) (⟨472010041,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_346j10 n796_10_347j10
private theorem n796_8_86j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58995757,209715200,by decide,by decide⟩ : ℚ) (⟨472010041,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_172j10 n796_9_173j10
private theorem n796_9_174j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472010041,1677721600,by decide,by decide⟩ : ℚ) (⟨1593083557,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_174v (by simp) n796_9_174t10
private theorem n796_10_350j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1593083557,5662310400,by decide,by decide⟩ : ℚ) (⟨12745066537,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_350v (by simp) n796_10_350t10
private theorem n796_10_351j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12745066537,45298483200,by decide,by decide⟩ : ℚ) (⟨921981,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_351v (by simp) n796_10_351t10
private theorem n796_9_175j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1593083557,5662310400,by decide,by decide⟩ : ℚ) (⟨921981,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_350j10 n796_10_351j10
private theorem n796_8_87j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472010041,1677721600,by decide,by decide⟩ : ℚ) (⟨921981,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_174j10 n796_9_175j10
private theorem n796_7_43j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨58995757,209715200,by decide,by decide⟩ : ℚ) (⟨921981,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_86j10 n796_8_87j10
private theorem n796_6_21j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7373107,26214400,by decide,by decide⟩ : ℚ) (⟨921981,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_42j10 n796_7_43j10
private theorem n796_5_10j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115163,409600,by decide,by decide⟩ : ℚ) (⟨921981,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_20j10 n796_6_21j10
private theorem n796_9_176j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨921981,3276800,by decide,by decide⟩ : ℚ) (⟨12745864871,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_176v (by simp) n796_9_176t10
private theorem n796_10_354j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12745864871,45298483200,by decide,by decide⟩ : ℚ) (⟨1593283139,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_354v (by simp) n796_10_354t10
private theorem n796_10_355j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1593283139,5662310400,by decide,by decide⟩ : ℚ) (⟨472098743,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_355v (by simp) n796_10_355t10
private theorem n796_9_177j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12745864871,45298483200,by decide,by decide⟩ : ℚ) (⟨472098743,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_354j10 n796_10_355j10
private theorem n796_8_88j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨921981,3276800,by decide,by decide⟩ : ℚ) (⟨472098743,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_176j10 n796_9_177j10
private theorem n796_9_178j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472098743,1677721600,by decide,by decide⟩ : ℚ) (⟨199172933,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_178v (by simp) n796_9_178t10
private theorem n796_10_358j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199172933,707788800,by decide,by decide⟩ : ℚ) (⟨12747470059,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_358v (by simp) n796_10_358t10
private theorem n796_10_359j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12747470059,45298483200,by decide,by decide⟩ : ℚ) (⟨59017931,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_359v (by simp) n796_10_359t10
private theorem n796_9_179j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199172933,707788800,by decide,by decide⟩ : ℚ) (⟨59017931,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_358j10 n796_10_359j10
private theorem n796_8_89j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472098743,1677721600,by decide,by decide⟩ : ℚ) (⟨59017931,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_178j10 n796_9_179j10
private theorem n796_7_44j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨921981,3276800,by decide,by decide⟩ : ℚ) (⟨59017931,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_88j10 n796_8_89j10
private theorem n796_9_180j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59017931,209715200,by decide,by decide⟩ : ℚ) (⟨12748276817,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_180v (by simp) n796_9_180t10
private theorem n796_10_362j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12748276817,45298483200,by decide,by decide⟩ : ℚ) (⟨3112471,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_362v (by simp) n796_10_362t10
private theorem n796_10_363j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨3112471,11059200,by decide,by decide⟩ : ℚ) (⟨472188381,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_363v (by simp) n796_10_363t10
private theorem n796_9_181j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12748276817,45298483200,by decide,by decide⟩ : ℚ) (⟨472188381,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_362j10 n796_10_363j10
private theorem n796_8_90j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59017931,209715200,by decide,by decide⟩ : ℚ) (⟨472188381,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_180j10 n796_9_181j10
private theorem n796_9_182j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472188381,1677721600,by decide,by decide⟩ : ℚ) (⟨1593686503,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_182v (by simp) n796_9_182t10
private theorem n796_10_366j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1593686503,5662310400,by decide,by decide⟩ : ℚ) (⟨12749898421,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_366v (by simp) n796_10_366t10
private theorem n796_10_367j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12749898421,45298483200,by decide,by decide⟩ : ℚ) (⟨7378649,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_367v (by simp) n796_10_367t10
private theorem n796_9_183j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1593686503,5662310400,by decide,by decide⟩ : ℚ) (⟨7378649,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_366j10 n796_10_367j10
private theorem n796_8_91j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472188381,1677721600,by decide,by decide⟩ : ℚ) (⟨7378649,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_182j10 n796_9_183j10
private theorem n796_7_45j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59017931,209715200,by decide,by decide⟩ : ℚ) (⟨7378649,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_90j10 n796_8_91j10
private theorem n796_6_22j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨921981,3276800,by decide,by decide⟩ : ℚ) (⟨7378649,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_44j10 n796_7_45j10
private theorem n796_9_184j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7378649,26214400,by decide,by decide⟩ : ℚ) (⟨12750713171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_184v (by simp) n796_9_184t10
private theorem n796_10_370j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12750713171,45298483200,by decide,by decide⟩ : ℚ) (⟨1593890189,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_370v (by simp) n796_10_370t10
private theorem n796_10_371j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1593890189,5662310400,by decide,by decide⟩ : ℚ) (⟨472278907,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_371v (by simp) n796_10_371t10
private theorem n796_9_185j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12750713171,45298483200,by decide,by decide⟩ : ℚ) (⟨472278907,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_370j10 n796_10_371j10
private theorem n796_8_92j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7378649,26214400,by decide,by decide⟩ : ℚ) (⟨472278907,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_184j10 n796_9_185j10
private theorem n796_9_186j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472278907,1677721600,by decide,by decide⟩ : ℚ) (⟨24906133,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_186v (by simp) n796_9_186t10
private theorem n796_10_374j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨24906133,88473600,by decide,by decide⟩ : ℚ) (⟨12752350327,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_374v (by simp) n796_10_374t10
private theorem n796_10_375j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12752350327,45298483200,by decide,by decide⟩ : ℚ) (⟨59040561,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_375v (by simp) n796_10_375t10
private theorem n796_9_187j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨24906133,88473600,by decide,by decide⟩ : ℚ) (⟨59040561,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_374j10 n796_10_375j10
private theorem n796_8_93j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472278907,1677721600,by decide,by decide⟩ : ℚ) (⟨59040561,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_186j10 n796_9_187j10
private theorem n796_7_46j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7378649,26214400,by decide,by decide⟩ : ℚ) (⟨59040561,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_92j10 n796_8_93j10
private theorem n796_9_188j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59040561,209715200,by decide,by decide⟩ : ℚ) (⟨12753172637,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_188v (by simp) n796_9_188t10
private theorem n796_10_378j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12753172637,45298483200,by decide,by decide⟩ : ℚ) (⟨199274761,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_378v (by simp) n796_10_378t10
private theorem n796_10_379j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199274761,707788800,by decide,by decide⟩ : ℚ) (⟨472370273,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_379v (by simp) n796_10_379t10
private theorem n796_9_189j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12753172637,45298483200,by decide,by decide⟩ : ℚ) (⟨472370273,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_378j10 n796_10_379j10
private theorem n796_8_94j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59040561,209715200,by decide,by decide⟩ : ℚ) (⟨472370273,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_188j10 n796_9_189j10
private theorem n796_9_190j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472370273,1677721600,by decide,by decide⟩ : ℚ) (⟨1594301329,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_190v (by simp) n796_9_190t10
private theorem n796_10_382j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1594301329,5662310400,by decide,by decide⟩ : ℚ) (⟨12754824481,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_382v (by simp) n796_10_382t10
private theorem n796_10_383j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12754824481,45298483200,by decide,by decide⟩ : ℚ) (⟨14417,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_383v (by simp) n796_10_383t10
private theorem n796_9_191j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1594301329,5662310400,by decide,by decide⟩ : ℚ) (⟨14417,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_382j10 n796_10_383j10
private theorem n796_8_95j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472370273,1677721600,by decide,by decide⟩ : ℚ) (⟨14417,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_190j10 n796_9_191j10
private theorem n796_7_47j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59040561,209715200,by decide,by decide⟩ : ℚ) (⟨14417,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_94j10 n796_8_95j10
private theorem n796_6_23j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7378649,26214400,by decide,by decide⟩ : ℚ) (⟨14417,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_46j10 n796_7_47j10
private theorem n796_5_11j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨921981,3276800,by decide,by decide⟩ : ℚ) (⟨14417,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_22j10 n796_6_23j10
private theorem n796_4_5j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115163,409600,by decide,by decide⟩ : ℚ) (⟨14417,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_10j10 n796_5_11j10
private theorem n796_3_2j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1797,6400,by decide,by decide⟩ : ℚ) (⟨14417,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_4_4j10 n796_4_5j10
private theorem n796_9_192j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14417,51200,by decide,by decide⟩ : ℚ) (⟨12755653919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_192v (by simp) n796_9_192t10
private theorem n796_10_386j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12755653919,45298483200,by decide,by decide⟩ : ℚ) (⟨1594508687,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_386v (by simp) n796_10_386t10
private theorem n796_10_387j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1594508687,5662310400,by decide,by decide⟩ : ℚ) (⟨472462431,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_387v (by simp) n796_10_387t10
private theorem n796_9_193j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12755653919,45298483200,by decide,by decide⟩ : ℚ) (⟨472462431,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_386j10 n796_10_387j10
private theorem n796_8_96j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14417,51200,by decide,by decide⟩ : ℚ) (⟨472462431,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_192j10 n796_9_193j10
private theorem n796_9_194j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472462431,1677721600,by decide,by decide⟩ : ℚ) (⟨199326599,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_194v (by simp) n796_9_194t10
private theorem n796_10_390j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199326599,707788800,by decide,by decide⟩ : ℚ) (⟨12757319587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_390v (by simp) n796_10_390t10
private theorem n796_10_391j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12757319587,45298483200,by decide,by decide⟩ : ℚ) (⟨59063599,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_391v (by simp) n796_10_391t10
private theorem n796_9_195j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199326599,707788800,by decide,by decide⟩ : ℚ) (⟨59063599,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_390j10 n796_10_391j10
private theorem n796_8_97j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472462431,1677721600,by decide,by decide⟩ : ℚ) (⟨59063599,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_194j10 n796_9_195j10
private theorem n796_7_48j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14417,51200,by decide,by decide⟩ : ℚ) (⟨59063599,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_96j10 n796_8_97j10
private theorem n796_9_196j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59063599,209715200,by decide,by decide⟩ : ℚ) (⟨12758155721,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_196v (by simp) n796_9_196t10
private theorem n796_10_394j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12758155721,45298483200,by decide,by decide⟩ : ℚ) (⟨24919091,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_394v (by simp) n796_10_394t10
private theorem n796_10_395j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨24919091,88473600,by decide,by decide⟩ : ℚ) (⟨472555333,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_395v (by simp) n796_10_395t10
private theorem n796_9_197j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12758155721,45298483200,by decide,by decide⟩ : ℚ) (⟨472555333,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_394j10 n796_10_395j10
private theorem n796_8_98j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59063599,209715200,by decide,by decide⟩ : ℚ) (⟨472555333,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_196j10 n796_9_197j10
private theorem n796_9_198j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472555333,1677721600,by decide,by decide⟩ : ℚ) (⟨1594926739,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_198v (by simp) n796_9_198t10
private theorem n796_10_398j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1594926739,5662310400,by decide,by decide⟩ : ℚ) (⟨12759834349,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_398v (by simp) n796_10_398t10
private theorem n796_10_399j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12759834349,45298483200,by decide,by decide⟩ : ℚ) (⟨7384407,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_399v (by simp) n796_10_399t10
private theorem n796_9_199j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1594926739,5662310400,by decide,by decide⟩ : ℚ) (⟨7384407,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_398j10 n796_10_399j10
private theorem n796_8_99j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472555333,1677721600,by decide,by decide⟩ : ℚ) (⟨7384407,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_198j10 n796_9_199j10
private theorem n796_7_49j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59063599,209715200,by decide,by decide⟩ : ℚ) (⟨7384407,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_98j10 n796_8_99j10
private theorem n796_6_24j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14417,51200,by decide,by decide⟩ : ℚ) (⟨7384407,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_48j10 n796_7_49j10
private theorem n796_9_200j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7384407,26214400,by decide,by decide⟩ : ℚ) (⟨12760676747,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_200v (by simp) n796_9_200t10
private theorem n796_10_402j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12760676747,45298483200,by decide,by decide⟩ : ℚ) (⟨1595137337,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_402v (by simp) n796_10_402t10
private theorem n796_10_403j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1595137337,5662310400,by decide,by decide⟩ : ℚ) (⟨472648931,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_403v (by simp) n796_10_403t10
private theorem n796_9_201j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12760676747,45298483200,by decide,by decide⟩ : ℚ) (⟨472648931,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_402j10 n796_10_403j10
private theorem n796_8_100j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7384407,26214400,by decide,by decide⟩ : ℚ) (⟨472648931,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_200j10 n796_9_201j10
private theorem n796_9_202j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472648931,1677721600,by decide,by decide⟩ : ℚ) (⟨3115709,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_202v (by simp) n796_9_202t10
private theorem n796_10_406j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨3115709,11059200,by decide,by decide⟩ : ℚ) (⟨12762367471,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_406v (by simp) n796_10_406t10
private theorem n796_10_407j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12762367471,45298483200,by decide,by decide⟩ : ℚ) (⟨59086997,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_407v (by simp) n796_10_407t10
private theorem n796_9_203j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨3115709,11059200,by decide,by decide⟩ : ℚ) (⟨59086997,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_406j10 n796_10_407j10
private theorem n796_8_101j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472648931,1677721600,by decide,by decide⟩ : ℚ) (⟨59086997,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_202j10 n796_9_203j10
private theorem n796_7_50j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7384407,26214400,by decide,by decide⟩ : ℚ) (⟨59086997,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_100j10 n796_8_101j10
private theorem n796_9_204j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59086997,209715200,by decide,by decide⟩ : ℚ) (⟨12763215701,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_204v (by simp) n796_9_204t10
private theorem n796_10_410j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12763215701,45298483200,by decide,by decide⟩ : ℚ) (⟨199431883,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_410v (by simp) n796_10_410t10
private theorem n796_10_411j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199431883,707788800,by decide,by decide⟩ : ℚ) (⟨472743177,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_411v (by simp) n796_10_411t10
private theorem n796_9_205j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12763215701,45298483200,by decide,by decide⟩ : ℚ) (⟨472743177,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_410j10 n796_10_411j10
private theorem n796_8_102j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59086997,209715200,by decide,by decide⟩ : ℚ) (⟨472743177,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_204j10 n796_9_205j10
private theorem n796_9_206j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472743177,1677721600,by decide,by decide⟩ : ℚ) (⟨1595561437,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_206v (by simp) n796_9_206t10
private theorem n796_10_414j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1595561437,5662310400,by decide,by decide⟩ : ℚ) (⟨12764917657,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_414v (by simp) n796_10_414t10
private theorem n796_10_415j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12764917657,45298483200,by decide,by decide⟩ : ℚ) (⟨923419,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_415v (by simp) n796_10_415t10
private theorem n796_9_207j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1595561437,5662310400,by decide,by decide⟩ : ℚ) (⟨923419,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_414j10 n796_10_415j10
private theorem n796_8_103j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472743177,1677721600,by decide,by decide⟩ : ℚ) (⟨923419,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_206j10 n796_9_207j10
private theorem n796_7_51j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59086997,209715200,by decide,by decide⟩ : ℚ) (⟨923419,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_102j10 n796_8_103j10
private theorem n796_6_25j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7384407,26214400,by decide,by decide⟩ : ℚ) (⟨923419,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_50j10 n796_7_51j10
private theorem n796_5_12j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14417,51200,by decide,by decide⟩ : ℚ) (⟨923419,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_24j10 n796_6_25j10
private theorem n796_9_208j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨923419,3276800,by decide,by decide⟩ : ℚ) (⟨12765771287,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_208v (by simp) n796_9_208t10
private theorem n796_10_418j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12765771287,45298483200,by decide,by decide⟩ : ℚ) (⟨1595774843,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_418v (by simp) n796_10_418t10
private theorem n796_10_419j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1595774843,5662310400,by decide,by decide⟩ : ℚ) (⟨472838023,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_419v (by simp) n796_10_419t10
private theorem n796_9_209j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12765771287,45298483200,by decide,by decide⟩ : ℚ) (⟨472838023,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_418j10 n796_10_419j10
private theorem n796_8_104j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨923419,3276800,by decide,by decide⟩ : ℚ) (⟨472838023,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_208j10 n796_9_209j10
private theorem n796_9_210j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472838023,1677721600,by decide,by decide⟩ : ℚ) (⟨199485233,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_210v (by simp) n796_9_210t10
private theorem n796_10_422j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199485233,707788800,by decide,by decide⟩ : ℚ) (⟨12767483611,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_422v (by simp) n796_10_422t10
private theorem n796_10_423j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12767483611,45298483200,by decide,by decide⟩ : ℚ) (⟨59110707,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_423v (by simp) n796_10_423t10
private theorem n796_9_211j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199485233,707788800,by decide,by decide⟩ : ℚ) (⟨59110707,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_422j10 n796_10_423j10
private theorem n796_8_105j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472838023,1677721600,by decide,by decide⟩ : ℚ) (⟨59110707,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_210j10 n796_9_211j10
private theorem n796_7_52j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨923419,3276800,by decide,by decide⟩ : ℚ) (⟨59110707,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_104j10 n796_8_105j10
private theorem n796_9_212j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59110707,209715200,by decide,by decide⟩ : ℚ) (⟨12768342209,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_212v (by simp) n796_9_212t10
private theorem n796_10_426j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12768342209,45298483200,by decide,by decide⟩ : ℚ) (⟨48709,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_426v (by simp) n796_10_426t10
private theorem n796_10_427j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨48709,172800,by decide,by decide⟩ : ℚ) (⟨472933421,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_427v (by simp) n796_10_427t10
private theorem n796_9_213j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12768342209,45298483200,by decide,by decide⟩ : ℚ) (⟨472933421,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_426j10 n796_10_427j10
private theorem n796_8_106j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59110707,209715200,by decide,by decide⟩ : ℚ) (⟨472933421,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_212j10 n796_9_213j10
private theorem n796_9_214j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472933421,1677721600,by decide,by decide⟩ : ℚ) (⟨1596204127,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_214v (by simp) n796_9_214t10
private theorem n796_10_430j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1596204127,5662310400,by decide,by decide⟩ : ℚ) (⟨12770064037,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_430v (by simp) n796_10_430t10
private theorem n796_10_431j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12770064037,45298483200,by decide,by decide⟩ : ℚ) (⟨7390333,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_431v (by simp) n796_10_431t10
private theorem n796_9_215j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1596204127,5662310400,by decide,by decide⟩ : ℚ) (⟨7390333,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_430j10 n796_10_431j10
private theorem n796_8_107j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨472933421,1677721600,by decide,by decide⟩ : ℚ) (⟨7390333,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_214j10 n796_9_215j10
private theorem n796_7_53j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59110707,209715200,by decide,by decide⟩ : ℚ) (⟨7390333,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_106j10 n796_8_107j10
private theorem n796_6_26j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨923419,3276800,by decide,by decide⟩ : ℚ) (⟨7390333,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_52j10 n796_7_53j10
private theorem n796_9_216j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7390333,26214400,by decide,by decide⟩ : ℚ) (⟨12770927171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_216v (by simp) n796_9_216t10
private theorem n796_10_434j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12770927171,45298483200,by decide,by decide⟩ : ℚ) (⟨1596419909,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_434v (by simp) n796_10_434t10
private theorem n796_10_435j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1596419909,5662310400,by decide,by decide⟩ : ℚ) (⟨473029323,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_435v (by simp) n796_10_435t10
private theorem n796_9_217j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12770927171,45298483200,by decide,by decide⟩ : ℚ) (⟨473029323,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_434j10 n796_10_435j10
private theorem n796_8_108j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7390333,26214400,by decide,by decide⟩ : ℚ) (⟨473029323,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_216j10 n796_9_217j10
private theorem n796_9_218j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473029323,1677721600,by decide,by decide⟩ : ℚ) (⟨24945751,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_218v (by simp) n796_9_218t10
private theorem n796_10_438j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨24945751,88473600,by decide,by decide⟩ : ℚ) (⟨12772657639,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_438v (by simp) n796_10_438t10
private theorem n796_10_439j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12772657639,45298483200,by decide,by decide⟩ : ℚ) (⟨59134681,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_439v (by simp) n796_10_439t10
private theorem n796_9_219j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨24945751,88473600,by decide,by decide⟩ : ℚ) (⟨59134681,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_438j10 n796_10_439j10
private theorem n796_8_109j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473029323,1677721600,by decide,by decide⟩ : ℚ) (⟨59134681,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_218j10 n796_9_219j10
private theorem n796_7_54j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7390333,26214400,by decide,by decide⟩ : ℚ) (⟨59134681,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_108j10 n796_8_109j10
private theorem n796_9_220j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59134681,209715200,by decide,by decide⟩ : ℚ) (⟨12773524877,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_220v (by simp) n796_9_220t10
private theorem n796_10_442j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12773524877,45298483200,by decide,by decide⟩ : ℚ) (⟨199593109,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_442v (by simp) n796_10_442t10
private theorem n796_10_443j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199593109,707788800,by decide,by decide⟩ : ℚ) (⟨473125681,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_443v (by simp) n796_10_443t10
private theorem n796_9_221j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12773524877,45298483200,by decide,by decide⟩ : ℚ) (⟨473125681,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_442j10 n796_10_443j10
private theorem n796_8_110j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59134681,209715200,by decide,by decide⟩ : ℚ) (⟨473125681,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_220j10 n796_9_221j10
private theorem n796_9_222j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473125681,1677721600,by decide,by decide⟩ : ℚ) (⟨1596853513,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_222v (by simp) n796_9_222t10
private theorem n796_10_446j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1596853513,5662310400,by decide,by decide⟩ : ℚ) (⟨12775263121,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_446v (by simp) n796_10_446t10
private theorem n796_10_447j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12775263121,45298483200,by decide,by decide⟩ : ℚ) (⟨115521,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_447v (by simp) n796_10_447t10
private theorem n796_9_223j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1596853513,5662310400,by decide,by decide⟩ : ℚ) (⟨115521,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_446j10 n796_10_447j10
private theorem n796_8_111j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473125681,1677721600,by decide,by decide⟩ : ℚ) (⟨115521,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_222j10 n796_9_223j10
private theorem n796_7_55j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59134681,209715200,by decide,by decide⟩ : ℚ) (⟨115521,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_110j10 n796_8_111j10
private theorem n796_6_27j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7390333,26214400,by decide,by decide⟩ : ℚ) (⟨115521,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_54j10 n796_7_55j10
private theorem n796_5_13j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨923419,3276800,by decide,by decide⟩ : ℚ) (⟨115521,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_26j10 n796_6_27j10
private theorem n796_4_6j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14417,51200,by decide,by decide⟩ : ℚ) (⟨115521,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_12j10 n796_5_13j10
private theorem n796_9_224j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115521,409600,by decide,by decide⟩ : ℚ) (⟨12776134031,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_224v (by simp) n796_9_224t10
private theorem n796_10_450j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12776134031,45298483200,by decide,by decide⟩ : ℚ) (⟨1597071239,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_450v (by simp) n796_10_450t10
private theorem n796_10_451j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1597071239,5662310400,by decide,by decide⟩ : ℚ) (⟨473222447,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_451v (by simp) n796_10_451t10
private theorem n796_9_225j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12776134031,45298483200,by decide,by decide⟩ : ℚ) (⟨473222447,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_450j10 n796_10_451j10
private theorem n796_8_112j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115521,409600,by decide,by decide⟩ : ℚ) (⟨473222447,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_224j10 n796_9_225j10
private theorem n796_9_226j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473222447,1677721600,by decide,by decide⟩ : ℚ) (⟨199647539,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_226v (by simp) n796_9_226t10
private theorem n796_10_454j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199647539,707788800,by decide,by decide⟩ : ℚ) (⟨12777879187,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_454v (by simp) n796_10_454t10
private theorem n796_10_455j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12777879187,45298483200,by decide,by decide⟩ : ℚ) (⟨59158871,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_455v (by simp) n796_10_455t10
private theorem n796_9_227j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199647539,707788800,by decide,by decide⟩ : ℚ) (⟨59158871,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_454j10 n796_10_455j10
private theorem n796_8_113j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473222447,1677721600,by decide,by decide⟩ : ℚ) (⟨59158871,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_226j10 n796_9_227j10
private theorem n796_7_56j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115521,409600,by decide,by decide⟩ : ℚ) (⟨59158871,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_112j10 n796_8_113j10
private theorem n796_9_228j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59158871,209715200,by decide,by decide⟩ : ℚ) (⟨12778753337,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_228v (by simp) n796_9_228t10
private theorem n796_10_458j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12778753337,45298483200,by decide,by decide⟩ : ℚ) (⟨24959357,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_458v (by simp) n796_10_458t10
private theorem n796_10_459j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨24959357,88473600,by decide,by decide⟩ : ℚ) (⟨473319573,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_459v (by simp) n796_10_459t10
private theorem n796_9_229j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12778753337,45298483200,by decide,by decide⟩ : ℚ) (⟨473319573,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_458j10 n796_10_459j10
private theorem n796_8_114j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59158871,209715200,by decide,by decide⟩ : ℚ) (⟨473319573,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_228j10 n796_9_229j10
private theorem n796_9_230j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473319573,1677721600,by decide,by decide⟩ : ℚ) (⟨1597508299,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_230v (by simp) n796_9_230t10
private theorem n796_10_462j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1597508299,5662310400,by decide,by decide⟩ : ℚ) (⟨12780504541,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_462v (by simp) n796_10_462t10
private theorem n796_10_463j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12780504541,45298483200,by decide,by decide⟩ : ℚ) (⟨7396379,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_463v (by simp) n796_10_463t10
private theorem n796_9_231j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1597508299,5662310400,by decide,by decide⟩ : ℚ) (⟨7396379,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_462j10 n796_10_463j10
private theorem n796_8_115j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473319573,1677721600,by decide,by decide⟩ : ℚ) (⟨7396379,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_230j10 n796_9_231j10
private theorem n796_7_57j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59158871,209715200,by decide,by decide⟩ : ℚ) (⟨7396379,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_114j10 n796_8_115j10
private theorem n796_6_28j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115521,409600,by decide,by decide⟩ : ℚ) (⟨7396379,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_56j10 n796_7_57j10
private theorem n796_9_232j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7396379,26214400,by decide,by decide⟩ : ℚ) (⟨12781381499,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_232v (by simp) n796_9_232t10
private theorem n796_10_466j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12781381499,45298483200,by decide,by decide⟩ : ℚ) (⟨1597727537,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_466v (by simp) n796_10_466t10
private theorem n796_10_467j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1597727537,5662310400,by decide,by decide⟩ : ℚ) (⟨473417011,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_467v (by simp) n796_10_467t10
private theorem n796_9_233j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12781381499,45298483200,by decide,by decide⟩ : ℚ) (⟨473417011,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_466j10 n796_10_467j10
private theorem n796_8_116j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7396379,26214400,by decide,by decide⟩ : ℚ) (⟨473417011,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_232j10 n796_9_233j10
private theorem n796_9_234j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473417011,1677721600,by decide,by decide⟩ : ℚ) (⟨390097,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_234v (by simp) n796_9_234t10
private theorem n796_10_470j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨390097,1382400,by decide,by decide⟩ : ℚ) (⟨12783137887,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_470v (by simp) n796_10_470t10
private theorem n796_10_471j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12783137887,45298483200,by decide,by decide⟩ : ℚ) (⟨59183229,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_471v (by simp) n796_10_471t10
private theorem n796_9_235j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨390097,1382400,by decide,by decide⟩ : ℚ) (⟨59183229,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_470j10 n796_10_471j10
private theorem n796_8_117j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473417011,1677721600,by decide,by decide⟩ : ℚ) (⟨59183229,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_234j10 n796_9_235j10
private theorem n796_7_58j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7396379,26214400,by decide,by decide⟩ : ℚ) (⟨59183229,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_116j10 n796_8_117j10
private theorem n796_9_236j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59183229,209715200,by decide,by decide⟩ : ℚ) (⟨12784017221,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_236v (by simp) n796_9_236t10
private theorem n796_10_474j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12784017221,45298483200,by decide,by decide⟩ : ℚ) (⟨199757143,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_474v (by simp) n796_10_474t10
private theorem n796_10_475j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199757143,707788800,by decide,by decide⟩ : ℚ) (⟨473514713,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_475v (by simp) n796_10_475t10
private theorem n796_9_237j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12784017221,45298483200,by decide,by decide⟩ : ℚ) (⟨473514713,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_474j10 n796_10_475j10
private theorem n796_8_118j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59183229,209715200,by decide,by decide⟩ : ℚ) (⟨473514713,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_236j10 n796_9_237j10
private theorem n796_9_238j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473514713,1677721600,by decide,by decide⟩ : ℚ) (⟨1598167189,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_238v (by simp) n796_9_238t10
private theorem n796_10_478j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1598167189,5662310400,by decide,by decide⟩ : ℚ) (⟨12785777929,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_478v (by simp) n796_10_478t10
private theorem n796_10_479j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12785777929,45298483200,by decide,by decide⟩ : ℚ) (⟨924929,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_479v (by simp) n796_10_479t10
private theorem n796_9_239j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1598167189,5662310400,by decide,by decide⟩ : ℚ) (⟨924929,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_478j10 n796_10_479j10
private theorem n796_8_119j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473514713,1677721600,by decide,by decide⟩ : ℚ) (⟨924929,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_238j10 n796_9_239j10
private theorem n796_7_59j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59183229,209715200,by decide,by decide⟩ : ℚ) (⟨924929,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_118j10 n796_8_119j10
private theorem n796_6_29j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7396379,26214400,by decide,by decide⟩ : ℚ) (⟨924929,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_58j10 n796_7_59j10
private theorem n796_5_14j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115521,409600,by decide,by decide⟩ : ℚ) (⟨924929,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_28j10 n796_6_29j10
private theorem n796_9_240j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨924929,3276800,by decide,by decide⟩ : ℚ) (⟨12786659207,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_240v (by simp) n796_9_240t10
private theorem n796_10_482j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12786659207,45298483200,by decide,by decide⟩ : ℚ) (⟨1598387507,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_482v (by simp) n796_10_482t10
private theorem n796_10_483j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1598387507,5662310400,by decide,by decide⟩ : ℚ) (⟨473612631,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_483v (by simp) n796_10_483t10
private theorem n796_9_241j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12786659207,45298483200,by decide,by decide⟩ : ℚ) (⟨473612631,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_482j10 n796_10_483j10
private theorem n796_8_120j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨924929,3276800,by decide,by decide⟩ : ℚ) (⟨473612631,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_240j10 n796_9_241j10
private theorem n796_9_242j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473612631,1677721600,by decide,by decide⟩ : ℚ) (⟨199812221,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_242v (by simp) n796_9_242t10
private theorem n796_10_486j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199812221,707788800,by decide,by decide⟩ : ℚ) (⟨12788423371,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_486v (by simp) n796_10_486t10
private theorem n796_10_487j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12788423371,45298483200,by decide,by decide⟩ : ℚ) (⟨59207707,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_487v (by simp) n796_10_487t10
private theorem n796_9_243j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199812221,707788800,by decide,by decide⟩ : ℚ) (⟨59207707,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_486j10 n796_10_487j10
private theorem n796_8_121j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473612631,1677721600,by decide,by decide⟩ : ℚ) (⟨59207707,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_242j10 n796_9_243j10
private theorem n796_7_60j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨924929,3276800,by decide,by decide⟩ : ℚ) (⟨59207707,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_120j10 n796_8_121j10
private theorem n796_9_244j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59207707,209715200,by decide,by decide⟩ : ℚ) (⟨12789306161,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_244v (by simp) n796_9_244t10
private theorem n796_10_490j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12789306161,45298483200,by decide,by decide⟩ : ℚ) (⟨3122497,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_490v (by simp) n796_10_490t10
private theorem n796_10_491j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨3122497,11059200,by decide,by decide⟩ : ℚ) (⟨473710717,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_491v (by simp) n796_10_491t10
private theorem n796_9_245j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12789306161,45298483200,by decide,by decide⟩ : ℚ) (⟨473710717,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_490j10 n796_10_491j10
private theorem n796_8_122j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59207707,209715200,by decide,by decide⟩ : ℚ) (⟨473710717,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_244j10 n796_9_245j10
private theorem n796_9_246j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473710717,1677721600,by decide,by decide⟩ : ℚ) (⟨1598828887,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_246v (by simp) n796_9_246t10
private theorem n796_10_494j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1598828887,5662310400,by decide,by decide⟩ : ℚ) (⟨12791072917,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_494v (by simp) n796_10_494t10
private theorem n796_10_495j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12791072917,45298483200,by decide,by decide⟩ : ℚ) (⟨7402497,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_495v (by simp) n796_10_495t10
private theorem n796_9_247j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1598828887,5662310400,by decide,by decide⟩ : ℚ) (⟨7402497,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_494j10 n796_10_495j10
private theorem n796_8_123j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473710717,1677721600,by decide,by decide⟩ : ℚ) (⟨7402497,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_246j10 n796_9_247j10
private theorem n796_7_61j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59207707,209715200,by decide,by decide⟩ : ℚ) (⟨7402497,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_122j10 n796_8_123j10
private theorem n796_6_30j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨924929,3276800,by decide,by decide⟩ : ℚ) (⟨7402497,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_60j10 n796_7_61j10
private theorem n796_9_248j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7402497,26214400,by decide,by decide⟩ : ℚ) (⟨12791956787,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_248v (by simp) n796_9_248t10
private theorem n796_10_498j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12791956787,45298483200,by decide,by decide⟩ : ℚ) (⟨1599049853,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_498v (by simp) n796_10_498t10
private theorem n796_10_499j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1599049853,5662310400,by decide,by decide⟩ : ℚ) (⟨473808923,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_499v (by simp) n796_10_499t10
private theorem n796_9_249j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12791956787,45298483200,by decide,by decide⟩ : ℚ) (⟨473808923,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_498j10 n796_10_499j10
private theorem n796_8_124j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7402497,26214400,by decide,by decide⟩ : ℚ) (⟨473808923,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_248j10 n796_9_249j10
private theorem n796_9_250j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473808923,1677721600,by decide,by decide⟩ : ℚ) (⟨24986881,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_250v (by simp) n796_9_250t10
private theorem n796_10_502j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨24986881,88473600,by decide,by decide⟩ : ℚ) (⟨12793725271,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_502v (by simp) n796_10_502t10
private theorem n796_10_503j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12793725271,45298483200,by decide,by decide⟩ : ℚ) (⟨59232257,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_503v (by simp) n796_10_503t10
private theorem n796_9_251j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨24986881,88473600,by decide,by decide⟩ : ℚ) (⟨59232257,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_502j10 n796_10_503j10
private theorem n796_8_125j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473808923,1677721600,by decide,by decide⟩ : ℚ) (⟨59232257,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_250j10 n796_9_251j10
private theorem n796_7_62j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7402497,26214400,by decide,by decide⟩ : ℚ) (⟨59232257,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_124j10 n796_8_125j10
private theorem n796_9_252j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59232257,209715200,by decide,by decide⟩ : ℚ) (⟨12794609789,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_252v (by simp) n796_9_252t10
private theorem n796_10_506j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12794609789,45298483200,by decide,by decide⟩ : ℚ) (⟨199922689,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_506v (by simp) n796_10_506t10
private theorem n796_10_507j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199922689,707788800,by decide,by decide⟩ : ℚ) (⟨473907201,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_507v (by simp) n796_10_507t10
private theorem n796_9_253j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12794609789,45298483200,by decide,by decide⟩ : ℚ) (⟨473907201,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_506j10 n796_10_507j10
private theorem n796_8_126j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59232257,209715200,by decide,by decide⟩ : ℚ) (⟨473907201,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_252j10 n796_9_253j10
private theorem n796_9_254j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473907201,1677721600,by decide,by decide⟩ : ℚ) (⟨1599492097,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_254v (by simp) n796_9_254t10
private theorem n796_10_510j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1599492097,5662310400,by decide,by decide⟩ : ℚ) (⟨12796379137,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_510v (by simp) n796_10_510t10
private theorem n796_10_511j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12796379137,45298483200,by decide,by decide⟩ : ℚ) (⟨113,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_511v (by simp) n796_10_511t10
private theorem n796_9_255j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1599492097,5662310400,by decide,by decide⟩ : ℚ) (⟨113,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_510j10 n796_10_511j10
private theorem n796_8_127j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨473907201,1677721600,by decide,by decide⟩ : ℚ) (⟨113,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_254j10 n796_9_255j10
private theorem n796_7_63j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59232257,209715200,by decide,by decide⟩ : ℚ) (⟨113,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_126j10 n796_8_127j10
private theorem n796_6_31j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7402497,26214400,by decide,by decide⟩ : ℚ) (⟨113,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_62j10 n796_7_63j10
private theorem n796_5_15j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨924929,3276800,by decide,by decide⟩ : ℚ) (⟨113,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_30j10 n796_6_31j10
private theorem n796_4_7j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115521,409600,by decide,by decide⟩ : ℚ) (⟨113,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_14j10 n796_5_15j10
private theorem n796_3_3j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14417,51200,by decide,by decide⟩ : ℚ) (⟨113,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_4_6j10 n796_4_7j10
private theorem n796_2_1j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1797,6400,by decide,by decide⟩ : ℚ) (⟨113,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_3_2j10 n796_3_3j10
private theorem n796_1_0j5 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨113,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n796_2_0j5 n796_2_1j5
private theorem n796_1_0j6 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨113,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n796_2_0j6 n796_2_1j6
private theorem n796_1_0j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨113,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_2_0j10 n796_2_1j10
private theorem n796_1_1j5 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨113,400,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_1_1v (by simp) n796_1_1t5
private theorem n796_1_1j6 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨113,400,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes56) n796_1_1v (fun _ => activeSpan56) n796_1_1t6
private theorem n796_9_256j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨113,400,by decide,by decide⟩ : ℚ) (⟨12797263871,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_256v (by simp) n796_9_256t10
private theorem n796_10_514j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12797263871,45298483200,by decide,by decide⟩ : ℚ) (⟨1599713279,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_514v (by simp) n796_10_514t10
private theorem n796_10_515j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1599713279,5662310400,by decide,by decide⟩ : ℚ) (⟨474005503,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_515v (by simp) n796_10_515t10
private theorem n796_9_257j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12797263871,45298483200,by decide,by decide⟩ : ℚ) (⟨474005503,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_514j10 n796_10_515j10
private theorem n796_8_128j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨113,400,by decide,by decide⟩ : ℚ) (⟨474005503,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_256j10 n796_9_257j10
private theorem n796_9_258j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474005503,1677721600,by decide,by decide⟩ : ℚ) (⟨199977983,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_258v (by simp) n796_9_258t10
private theorem n796_10_518j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199977983,707788800,by decide,by decide⟩ : ℚ) (⟨12799033219,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_518v (by simp) n796_10_518t10
private theorem n796_10_519j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12799033219,45298483200,by decide,by decide⟩ : ℚ) (⟨59256831,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_519v (by simp) n796_10_519t10
private theorem n796_9_259j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨199977983,707788800,by decide,by decide⟩ : ℚ) (⟨59256831,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_518j10 n796_10_519j10
private theorem n796_8_129j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474005503,1677721600,by decide,by decide⟩ : ℚ) (⟨59256831,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_258j10 n796_9_259j10
private theorem n796_7_64j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨113,400,by decide,by decide⟩ : ℚ) (⟨59256831,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_128j10 n796_8_129j10
private theorem n796_9_260j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59256831,209715200,by decide,by decide⟩ : ℚ) (⟨12799917737,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_260v (by simp) n796_9_260t10
private theorem n796_10_522j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12799917737,45298483200,by decide,by decide⟩ : ℚ) (⟨25000703,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_522v (by simp) n796_10_522t10
private theorem n796_10_523j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨25000703,88473600,by decide,by decide⟩ : ℚ) (⟨474103781,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_523v (by simp) n796_10_523t10
private theorem n796_9_261j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12799917737,45298483200,by decide,by decide⟩ : ℚ) (⟨474103781,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_522j10 n796_10_523j10
private theorem n796_8_130j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59256831,209715200,by decide,by decide⟩ : ℚ) (⟨474103781,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_260j10 n796_9_261j10
private theorem n796_9_262j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474103781,1677721600,by decide,by decide⟩ : ℚ) (⟨1600155523,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_262v (by simp) n796_9_262t10
private theorem n796_10_526j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1600155523,5662310400,by decide,by decide⟩ : ℚ) (⟨12801686221,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_526v (by simp) n796_10_526t10
private theorem n796_10_527j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12801686221,45298483200,by decide,by decide⟩ : ℚ) (⟨7408639,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_527v (by simp) n796_10_527t10
private theorem n796_9_263j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1600155523,5662310400,by decide,by decide⟩ : ℚ) (⟨7408639,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_526j10 n796_10_527j10
private theorem n796_8_131j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474103781,1677721600,by decide,by decide⟩ : ℚ) (⟨7408639,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_262j10 n796_9_263j10
private theorem n796_7_65j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59256831,209715200,by decide,by decide⟩ : ℚ) (⟨7408639,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_130j10 n796_8_131j10
private theorem n796_6_32j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨113,400,by decide,by decide⟩ : ℚ) (⟨7408639,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_64j10 n796_7_65j10
private theorem n796_9_264j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7408639,26214400,by decide,by decide⟩ : ℚ) (⟨12802570091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_264v (by simp) n796_9_264t10
private theorem n796_10_530j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12802570091,45298483200,by decide,by decide⟩ : ℚ) (⟨1600376489,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_530v (by simp) n796_10_530t10
private theorem n796_10_531j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1600376489,5662310400,by decide,by decide⟩ : ℚ) (⟨474201987,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_531v (by simp) n796_10_531t10
private theorem n796_9_265j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12802570091,45298483200,by decide,by decide⟩ : ℚ) (⟨474201987,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_530j10 n796_10_531j10
private theorem n796_8_132j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7408639,26214400,by decide,by decide⟩ : ℚ) (⟨474201987,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_264j10 n796_9_265j10
private theorem n796_9_266j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474201987,1677721600,by decide,by decide⟩ : ℚ) (⟨3125951,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_266v (by simp) n796_9_266t10
private theorem n796_10_534j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨3125951,11059200,by decide,by decide⟩ : ℚ) (⟨12804336847,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_534v (by simp) n796_10_534t10
private theorem n796_10_535j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12804336847,45298483200,by decide,by decide⟩ : ℚ) (⟨59281381,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_535v (by simp) n796_10_535t10
private theorem n796_9_267j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨3125951,11059200,by decide,by decide⟩ : ℚ) (⟨59281381,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_534j10 n796_10_535j10
private theorem n796_8_133j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474201987,1677721600,by decide,by decide⟩ : ℚ) (⟨59281381,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_266j10 n796_9_267j10
private theorem n796_7_66j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7408639,26214400,by decide,by decide⟩ : ℚ) (⟨59281381,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_132j10 n796_8_133j10
private theorem n796_9_268j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59281381,209715200,by decide,by decide⟩ : ℚ) (⟨12805219637,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_268v (by simp) n796_9_268t10
private theorem n796_10_538j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12805219637,45298483200,by decide,by decide⟩ : ℚ) (⟨200088451,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_538v (by simp) n796_10_538t10
private theorem n796_10_539j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨200088451,707788800,by decide,by decide⟩ : ℚ) (⟨474300073,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_539v (by simp) n796_10_539t10
private theorem n796_9_269j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12805219637,45298483200,by decide,by decide⟩ : ℚ) (⟨474300073,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_538j10 n796_10_539j10
private theorem n796_8_134j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59281381,209715200,by decide,by decide⟩ : ℚ) (⟨474300073,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_268j10 n796_9_269j10
private theorem n796_9_270j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474300073,1677721600,by decide,by decide⟩ : ℚ) (⟨1600817869,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_270v (by simp) n796_9_270t10
private theorem n796_10_542j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1600817869,5662310400,by decide,by decide⟩ : ℚ) (⟨12806983801,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_542v (by simp) n796_10_542t10
private theorem n796_10_543j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12806983801,45298483200,by decide,by decide⟩ : ℚ) (⟨926463,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_543v (by simp) n796_10_543t10
private theorem n796_9_271j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1600817869,5662310400,by decide,by decide⟩ : ℚ) (⟨926463,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_542j10 n796_10_543j10
private theorem n796_8_135j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474300073,1677721600,by decide,by decide⟩ : ℚ) (⟨926463,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_270j10 n796_9_271j10
private theorem n796_7_67j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59281381,209715200,by decide,by decide⟩ : ℚ) (⟨926463,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_134j10 n796_8_135j10
private theorem n796_6_33j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7408639,26214400,by decide,by decide⟩ : ℚ) (⟨926463,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_66j10 n796_7_67j10
private theorem n796_5_16j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨113,400,by decide,by decide⟩ : ℚ) (⟨926463,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_32j10 n796_6_33j10
private theorem n796_9_272j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨926463,3276800,by decide,by decide⟩ : ℚ) (⟨12807865079,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_272v (by simp) n796_9_272t10
private theorem n796_10_546j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12807865079,45298483200,by decide,by decide⟩ : ℚ) (⟨1601038187,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_546v (by simp) n796_10_546t10
private theorem n796_10_547j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1601038187,5662310400,by decide,by decide⟩ : ℚ) (⟨474397991,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_547v (by simp) n796_10_547t10
private theorem n796_9_273j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12807865079,45298483200,by decide,by decide⟩ : ℚ) (⟨474397991,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_546j10 n796_10_547j10
private theorem n796_8_136j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨926463,3276800,by decide,by decide⟩ : ℚ) (⟨474397991,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_272j10 n796_9_273j10
private theorem n796_9_274j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474397991,1677721600,by decide,by decide⟩ : ℚ) (⟨200143529,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_274v (by simp) n796_9_274t10
private theorem n796_10_550j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨200143529,707788800,by decide,by decide⟩ : ℚ) (⟨12809625787,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_550v (by simp) n796_10_550t10
private theorem n796_10_551j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12809625787,45298483200,by decide,by decide⟩ : ℚ) (⟨59305859,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_551v (by simp) n796_10_551t10
private theorem n796_9_275j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨200143529,707788800,by decide,by decide⟩ : ℚ) (⟨59305859,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_550j10 n796_10_551j10
private theorem n796_8_137j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474397991,1677721600,by decide,by decide⟩ : ℚ) (⟨59305859,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_274j10 n796_9_275j10
private theorem n796_7_68j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨926463,3276800,by decide,by decide⟩ : ℚ) (⟨59305859,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_136j10 n796_8_137j10
private theorem n796_9_276j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59305859,209715200,by decide,by decide⟩ : ℚ) (⟨12810505121,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_276v (by simp) n796_9_276t10
private theorem n796_10_554j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12810505121,45298483200,by decide,by decide⟩ : ℚ) (⟨390959,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_554v (by simp) n796_10_554t10
private theorem n796_10_555j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨390959,1382400,by decide,by decide⟩ : ℚ) (⟨474495693,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_555v (by simp) n796_10_555t10
private theorem n796_9_277j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12810505121,45298483200,by decide,by decide⟩ : ℚ) (⟨474495693,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_554j10 n796_10_555j10
private theorem n796_8_138j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59305859,209715200,by decide,by decide⟩ : ℚ) (⟨474495693,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_276j10 n796_9_277j10
private theorem n796_9_278j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474495693,1677721600,by decide,by decide⟩ : ℚ) (⟨1601477839,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_278v (by simp) n796_9_278t10
private theorem n796_10_558j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1601477839,5662310400,by decide,by decide⟩ : ℚ) (⟨12812261509,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_558v (by simp) n796_10_558t10
private theorem n796_10_559j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12812261509,45298483200,by decide,by decide⟩ : ℚ) (⟨7414757,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_559v (by simp) n796_10_559t10
private theorem n796_9_279j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1601477839,5662310400,by decide,by decide⟩ : ℚ) (⟨7414757,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_558j10 n796_10_559j10
private theorem n796_8_139j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474495693,1677721600,by decide,by decide⟩ : ℚ) (⟨7414757,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_278j10 n796_9_279j10
private theorem n796_7_69j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59305859,209715200,by decide,by decide⟩ : ℚ) (⟨7414757,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_138j10 n796_8_139j10
private theorem n796_6_34j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨926463,3276800,by decide,by decide⟩ : ℚ) (⟨7414757,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_68j10 n796_7_69j10
private theorem n796_9_280j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7414757,26214400,by decide,by decide⟩ : ℚ) (⟨12813138467,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_280v (by simp) n796_9_280t10
private theorem n796_10_562j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12813138467,45298483200,by decide,by decide⟩ : ℚ) (⟨1601697077,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_562v (by simp) n796_10_562t10
private theorem n796_10_563j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1601697077,5662310400,by decide,by decide⟩ : ℚ) (⟨474593131,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_563v (by simp) n796_10_563t10
private theorem n796_9_281j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12813138467,45298483200,by decide,by decide⟩ : ℚ) (⟨474593131,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_562j10 n796_10_563j10
private theorem n796_8_140j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7414757,26214400,by decide,by decide⟩ : ℚ) (⟨474593131,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_280j10 n796_9_281j10
private theorem n796_9_282j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474593131,1677721600,by decide,by decide⟩ : ℚ) (⟨25028227,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_282v (by simp) n796_9_282t10
private theorem n796_10_566j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨25028227,88473600,by decide,by decide⟩ : ℚ) (⟨12814889671,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_566v (by simp) n796_10_566t10
private theorem n796_10_567j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12814889671,45298483200,by decide,by decide⟩ : ℚ) (⟨59330217,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_567v (by simp) n796_10_567t10
private theorem n796_9_283j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨25028227,88473600,by decide,by decide⟩ : ℚ) (⟨59330217,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_566j10 n796_10_567j10
private theorem n796_8_141j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474593131,1677721600,by decide,by decide⟩ : ℚ) (⟨59330217,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_282j10 n796_9_283j10
private theorem n796_7_70j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7414757,26214400,by decide,by decide⟩ : ℚ) (⟨59330217,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_140j10 n796_8_141j10
private theorem n796_9_284j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59330217,209715200,by decide,by decide⟩ : ℚ) (⟨12815763821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_284v (by simp) n796_9_284t10
private theorem n796_10_570j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12815763821,45298483200,by decide,by decide⟩ : ℚ) (⟨200253133,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_570v (by simp) n796_10_570t10
private theorem n796_10_571j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨200253133,707788800,by decide,by decide⟩ : ℚ) (⟨474690257,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_571v (by simp) n796_10_571t10
private theorem n796_9_285j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12815763821,45298483200,by decide,by decide⟩ : ℚ) (⟨474690257,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_570j10 n796_10_571j10
private theorem n796_8_142j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59330217,209715200,by decide,by decide⟩ : ℚ) (⟨474690257,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_284j10 n796_9_285j10
private theorem n796_9_286j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474690257,1677721600,by decide,by decide⟩ : ℚ) (⟨1602134137,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_286v (by simp) n796_9_286t10
private theorem n796_10_574j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1602134137,5662310400,by decide,by decide⟩ : ℚ) (⟨12817508977,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_574v (by simp) n796_10_574t10
private theorem n796_10_575j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12817508977,45298483200,by decide,by decide⟩ : ℚ) (⟨115903,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_575v (by simp) n796_10_575t10
private theorem n796_9_287j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1602134137,5662310400,by decide,by decide⟩ : ℚ) (⟨115903,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_574j10 n796_10_575j10
private theorem n796_8_143j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474690257,1677721600,by decide,by decide⟩ : ℚ) (⟨115903,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_286j10 n796_9_287j10
private theorem n796_7_71j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59330217,209715200,by decide,by decide⟩ : ℚ) (⟨115903,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_142j10 n796_8_143j10
private theorem n796_6_35j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7414757,26214400,by decide,by decide⟩ : ℚ) (⟨115903,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_70j10 n796_7_71j10
private theorem n796_5_17j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨926463,3276800,by decide,by decide⟩ : ℚ) (⟨115903,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_34j10 n796_6_35j10
private theorem n796_4_8j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨113,400,by decide,by decide⟩ : ℚ) (⟨115903,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_16j10 n796_5_17j10
private theorem n796_9_288j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115903,409600,by decide,by decide⟩ : ℚ) (⟨12818379887,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_288v (by simp) n796_9_288t10
private theorem n796_10_578j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12818379887,45298483200,by decide,by decide⟩ : ℚ) (⟨1602351863,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_578v (by simp) n796_10_578t10
private theorem n796_10_579j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1602351863,5662310400,by decide,by decide⟩ : ℚ) (⟨474787023,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_579v (by simp) n796_10_579t10
private theorem n796_9_289j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12818379887,45298483200,by decide,by decide⟩ : ℚ) (⟨474787023,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_578j10 n796_10_579j10
private theorem n796_8_144j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115903,409600,by decide,by decide⟩ : ℚ) (⟨474787023,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_288j10 n796_9_289j10
private theorem n796_9_290j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474787023,1677721600,by decide,by decide⟩ : ℚ) (⟨200307563,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_290v (by simp) n796_9_290t10
private theorem n796_10_582j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨200307563,707788800,by decide,by decide⟩ : ℚ) (⟨12820118131,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_582v (by simp) n796_10_582t10
private theorem n796_10_583j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12820118131,45298483200,by decide,by decide⟩ : ℚ) (⟨59354407,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_583v (by simp) n796_10_583t10
private theorem n796_9_291j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨200307563,707788800,by decide,by decide⟩ : ℚ) (⟨59354407,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_582j10 n796_10_583j10
private theorem n796_8_145j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474787023,1677721600,by decide,by decide⟩ : ℚ) (⟨59354407,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_290j10 n796_9_291j10
private theorem n796_7_72j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115903,409600,by decide,by decide⟩ : ℚ) (⟨59354407,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_144j10 n796_8_145j10
private theorem n796_9_292j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59354407,209715200,by decide,by decide⟩ : ℚ) (⟨12820985369,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_292v (by simp) n796_9_292t10
private theorem n796_10_586j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12820985369,45298483200,by decide,by decide⟩ : ℚ) (⟨25041833,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_586v (by simp) n796_10_586t10
private theorem n796_10_587j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨25041833,88473600,by decide,by decide⟩ : ℚ) (⟨474883381,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_10_587v (by simp) n796_10_587t10
private theorem n796_9_293j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12820985369,45298483200,by decide,by decide⟩ : ℚ) (⟨474883381,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_10_586j10 n796_10_587j10
private theorem n796_8_146j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59354407,209715200,by decide,by decide⟩ : ℚ) (⟨474883381,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_292j10 n796_9_293j10
private theorem n796_9_294j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474883381,1677721600,by decide,by decide⟩ : ℚ) (⟨1602785467,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_294v (by simp) n796_9_294t10
private theorem n796_9_295j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1602785467,5662310400,by decide,by decide⟩ : ℚ) (⟨7420803,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_295v (by simp) n796_9_295t10
private theorem n796_8_147j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474883381,1677721600,by decide,by decide⟩ : ℚ) (⟨7420803,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_294j10 n796_9_295j10
private theorem n796_7_73j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59354407,209715200,by decide,by decide⟩ : ℚ) (⟨7420803,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_146j10 n796_8_147j10
private theorem n796_6_36j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115903,409600,by decide,by decide⟩ : ℚ) (⟨7420803,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_72j10 n796_7_73j10
private theorem n796_9_296j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7420803,26214400,by decide,by decide⟩ : ℚ) (⟨12823578971,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_296v (by simp) n796_9_296t10
private theorem n796_9_297j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12823578971,45298483200,by decide,by decide⟩ : ℚ) (⟨474979283,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_297v (by simp) n796_9_297t10
private theorem n796_8_148j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7420803,26214400,by decide,by decide⟩ : ℚ) (⟨474979283,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_296j10 n796_9_297j10
private theorem n796_9_298j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474979283,1677721600,by decide,by decide⟩ : ℚ) (⟨48923,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_298v (by simp) n796_9_298t10
private theorem n796_9_299j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨48923,172800,by decide,by decide⟩ : ℚ) (⟨59378381,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_299v (by simp) n796_9_299t10
private theorem n796_8_149j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨474979283,1677721600,by decide,by decide⟩ : ℚ) (⟨59378381,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_298j10 n796_9_299j10
private theorem n796_7_74j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7420803,26214400,by decide,by decide⟩ : ℚ) (⟨59378381,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_148j10 n796_8_149j10
private theorem n796_9_300j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59378381,209715200,by decide,by decide⟩ : ℚ) (⟨12826159397,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_300v (by simp) n796_9_300t10
private theorem n796_9_301j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12826159397,45298483200,by decide,by decide⟩ : ℚ) (⟨475074681,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_301v (by simp) n796_9_301t10
private theorem n796_8_150j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59378381,209715200,by decide,by decide⟩ : ℚ) (⟨475074681,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_300j10 n796_9_301j10
private theorem n796_9_302j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475074681,1677721600,by decide,by decide⟩ : ℚ) (⟨1603430533,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_302v (by simp) n796_9_302t10
private theorem n796_9_303j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1603430533,5662310400,by decide,by decide⟩ : ℚ) (⟨927973,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_303v (by simp) n796_9_303t10
private theorem n796_8_151j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475074681,1677721600,by decide,by decide⟩ : ℚ) (⟨927973,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_302j10 n796_9_303j10
private theorem n796_7_75j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59378381,209715200,by decide,by decide⟩ : ℚ) (⟨927973,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_150j10 n796_8_151j10
private theorem n796_6_37j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7420803,26214400,by decide,by decide⟩ : ℚ) (⟨927973,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_74j10 n796_7_75j10
private theorem n796_5_18j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115903,409600,by decide,by decide⟩ : ℚ) (⟨927973,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_36j10 n796_6_37j10
private theorem n796_9_304j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨927973,3276800,by decide,by decide⟩ : ℚ) (⟨12828725351,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_304v (by simp) n796_9_304t10
private theorem n796_9_305j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12828725351,45298483200,by decide,by decide⟩ : ℚ) (⟨475169527,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_305v (by simp) n796_9_305t10
private theorem n796_8_152j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨927973,3276800,by decide,by decide⟩ : ℚ) (⟨475169527,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_304j10 n796_9_305j10
private theorem n796_9_306j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475169527,1677721600,by decide,by decide⟩ : ℚ) (⟨200468789,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_306v (by simp) n796_9_306t10
private theorem n796_9_307j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨200468789,707788800,by decide,by decide⟩ : ℚ) (⟨59402091,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_307v (by simp) n796_9_307t10
private theorem n796_8_153j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475169527,1677721600,by decide,by decide⟩ : ℚ) (⟨59402091,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_306j10 n796_9_307j10
private theorem n796_7_76j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨927973,3276800,by decide,by decide⟩ : ℚ) (⟨59402091,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_152j10 n796_8_153j10
private theorem n796_9_308j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59402091,209715200,by decide,by decide⟩ : ℚ) (⟨12831275537,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_308v (by simp) n796_9_308t10
private theorem n796_9_309j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12831275537,45298483200,by decide,by decide⟩ : ℚ) (⟨475263773,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_309v (by simp) n796_9_309t10
private theorem n796_8_154j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59402091,209715200,by decide,by decide⟩ : ℚ) (⟨475263773,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_308j10 n796_9_309j10
private theorem n796_9_310j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475263773,1677721600,by decide,by decide⟩ : ℚ) (⟨1604068039,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_310v (by simp) n796_9_310t10
private theorem n796_9_311j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1604068039,5662310400,by decide,by decide⟩ : ℚ) (⟨7426729,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_311v (by simp) n796_9_311t10
private theorem n796_8_155j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475263773,1677721600,by decide,by decide⟩ : ℚ) (⟨7426729,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_310j10 n796_9_311j10
private theorem n796_7_77j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59402091,209715200,by decide,by decide⟩ : ℚ) (⟨7426729,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_154j10 n796_8_155j10
private theorem n796_6_38j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨927973,3276800,by decide,by decide⟩ : ℚ) (⟨7426729,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_76j10 n796_7_77j10
private theorem n796_9_312j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7426729,26214400,by decide,by decide⟩ : ℚ) (⟨12833808659,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_312v (by simp) n796_9_312t10
private theorem n796_9_313j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12833808659,45298483200,by decide,by decide⟩ : ℚ) (⟨475357371,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_313v (by simp) n796_9_313t10
private theorem n796_8_156j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7426729,26214400,by decide,by decide⟩ : ℚ) (⟨475357371,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_312j10 n796_9_313j10
private theorem n796_9_314j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475357371,1677721600,by decide,by decide⟩ : ℚ) (⟨25068493,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_314v (by simp) n796_9_314t10
private theorem n796_9_315j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨25068493,88473600,by decide,by decide⟩ : ℚ) (⟨59425489,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_315v (by simp) n796_9_315t10
private theorem n796_8_157j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475357371,1677721600,by decide,by decide⟩ : ℚ) (⟨59425489,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_314j10 n796_9_315j10
private theorem n796_7_78j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7426729,26214400,by decide,by decide⟩ : ℚ) (⟨59425489,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_156j10 n796_8_157j10
private theorem n796_9_316j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59425489,209715200,by decide,by decide⟩ : ℚ) (⟨12836323421,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_316v (by simp) n796_9_316t10
private theorem n796_9_317j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12836323421,45298483200,by decide,by decide⟩ : ℚ) (⟨475450273,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_317v (by simp) n796_9_317t10
private theorem n796_8_158j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59425489,209715200,by decide,by decide⟩ : ℚ) (⟨475450273,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_316j10 n796_9_317j10
private theorem n796_9_318j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475450273,1677721600,by decide,by decide⟩ : ℚ) (⟨1604696689,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_318v (by simp) n796_9_318t10
private theorem n796_9_319j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1604696689,5662310400,by decide,by decide⟩ : ℚ) (⟨14511,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_319v (by simp) n796_9_319t10
private theorem n796_8_159j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475450273,1677721600,by decide,by decide⟩ : ℚ) (⟨14511,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_318j10 n796_9_319j10
private theorem n796_7_79j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59425489,209715200,by decide,by decide⟩ : ℚ) (⟨14511,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_158j10 n796_8_159j10
private theorem n796_6_39j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7426729,26214400,by decide,by decide⟩ : ℚ) (⟨14511,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_78j10 n796_7_79j10
private theorem n796_5_19j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨927973,3276800,by decide,by decide⟩ : ℚ) (⟨14511,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_38j10 n796_6_39j10
private theorem n796_4_9j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨115903,409600,by decide,by decide⟩ : ℚ) (⟨14511,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_18j10 n796_5_19j10
private theorem n796_3_4j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨113,400,by decide,by decide⟩ : ℚ) (⟨14511,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_4_8j10 n796_4_9j10
private theorem n796_9_320j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14511,51200,by decide,by decide⟩ : ℚ) (⟨12838818527,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_320v (by simp) n796_9_320t10
private theorem n796_9_321j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨12838818527,45298483200,by decide,by decide⟩ : ℚ) (⟨475542431,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_321v (by simp) n796_9_321t10
private theorem n796_8_160j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14511,51200,by decide,by decide⟩ : ℚ) (⟨475542431,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_320j10 n796_9_321j10
private theorem n796_9_322j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475542431,1677721600,by decide,by decide⟩ : ℚ) (⟨200625911,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_322v (by simp) n796_9_322t10
private theorem n796_9_323j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨200625911,707788800,by decide,by decide⟩ : ℚ) (⟨59448527,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_9_323v (by simp) n796_9_323t10
private theorem n796_8_161j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475542431,1677721600,by decide,by decide⟩ : ℚ) (⟨59448527,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_9_322j10 n796_9_323j10
private theorem n796_7_80j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14511,51200,by decide,by decide⟩ : ℚ) (⟨59448527,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_160j10 n796_8_161j10
private theorem n796_8_162j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59448527,209715200,by decide,by decide⟩ : ℚ) (⟨475633797,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_162v (by simp) n796_8_162t10
private theorem n796_8_163j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475633797,1677721600,by decide,by decide⟩ : ℚ) (⟨7432487,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_163v (by simp) n796_8_163t10
private theorem n796_7_81j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59448527,209715200,by decide,by decide⟩ : ℚ) (⟨7432487,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_162j10 n796_8_163j10
private theorem n796_6_40j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14511,51200,by decide,by decide⟩ : ℚ) (⟨7432487,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_80j10 n796_7_81j10
private theorem n796_8_164j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7432487,26214400,by decide,by decide⟩ : ℚ) (⟨475724323,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_164v (by simp) n796_8_164t10
private theorem n796_8_165j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475724323,1677721600,by decide,by decide⟩ : ℚ) (⟨59471157,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_165v (by simp) n796_8_165t10
private theorem n796_7_82j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7432487,26214400,by decide,by decide⟩ : ℚ) (⟨59471157,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_164j10 n796_8_165j10
private theorem n796_8_166j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59471157,209715200,by decide,by decide⟩ : ℚ) (⟨475813961,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_166v (by simp) n796_8_166t10
private theorem n796_8_167j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475813961,1677721600,by decide,by decide⟩ : ℚ) (⟨929411,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_167v (by simp) n796_8_167t10
private theorem n796_7_83j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59471157,209715200,by decide,by decide⟩ : ℚ) (⟨929411,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_166j10 n796_8_167j10
private theorem n796_6_41j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7432487,26214400,by decide,by decide⟩ : ℚ) (⟨929411,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_82j10 n796_7_83j10
private theorem n796_5_20j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14511,51200,by decide,by decide⟩ : ℚ) (⟨929411,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_40j10 n796_6_41j10
private theorem n796_8_168j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨929411,3276800,by decide,by decide⟩ : ℚ) (⟨475902663,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_168v (by simp) n796_8_168t10
private theorem n796_8_169j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475902663,1677721600,by decide,by decide⟩ : ℚ) (⟨59493331,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_169v (by simp) n796_8_169t10
private theorem n796_7_84j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨929411,3276800,by decide,by decide⟩ : ℚ) (⟨59493331,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_168j10 n796_8_169j10
private theorem n796_8_170j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59493331,209715200,by decide,by decide⟩ : ℚ) (⟨475990381,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_170v (by simp) n796_8_170t10
private theorem n796_8_171j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨475990381,1677721600,by decide,by decide⟩ : ℚ) (⟨7438029,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_171v (by simp) n796_8_171t10
private theorem n796_7_85j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59493331,209715200,by decide,by decide⟩ : ℚ) (⟨7438029,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_170j10 n796_8_171j10
private theorem n796_6_42j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨929411,3276800,by decide,by decide⟩ : ℚ) (⟨7438029,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_84j10 n796_7_85j10
private theorem n796_8_172j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7438029,26214400,by decide,by decide⟩ : ℚ) (⟨476077067,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_172v (by simp) n796_8_172t10
private theorem n796_8_173j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨476077067,1677721600,by decide,by decide⟩ : ℚ) (⟨59515001,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_173v (by simp) n796_8_173t10
private theorem n796_7_86j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7438029,26214400,by decide,by decide⟩ : ℚ) (⟨59515001,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_172j10 n796_8_173j10
private theorem n796_8_174j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59515001,209715200,by decide,by decide⟩ : ℚ) (⟨476162673,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_174v (by simp) n796_8_174t10
private theorem n796_8_175j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨476162673,1677721600,by decide,by decide⟩ : ℚ) (⟨116261,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_175v (by simp) n796_8_175t10
private theorem n796_7_87j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59515001,209715200,by decide,by decide⟩ : ℚ) (⟨116261,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_174j10 n796_8_175j10
private theorem n796_6_43j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7438029,26214400,by decide,by decide⟩ : ℚ) (⟨116261,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_86j10 n796_7_87j10
private theorem n796_5_21j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨929411,3276800,by decide,by decide⟩ : ℚ) (⟨116261,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_42j10 n796_6_43j10
private theorem n796_4_10j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14511,51200,by decide,by decide⟩ : ℚ) (⟨116261,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_20j10 n796_5_21j10
private theorem n796_8_176j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨116261,409600,by decide,by decide⟩ : ℚ) (⟨476247151,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_176v (by simp) n796_8_176t10
private theorem n796_8_177j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨476247151,1677721600,by decide,by decide⟩ : ℚ) (⟨59536119,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_177v (by simp) n796_8_177t10
private theorem n796_7_88j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨116261,409600,by decide,by decide⟩ : ℚ) (⟨59536119,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_176j10 n796_8_177j10
private theorem n796_8_178j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59536119,209715200,by decide,by decide⟩ : ℚ) (⟨476330453,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_178v (by simp) n796_8_178t10
private theorem n796_8_179j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨476330453,1677721600,by decide,by decide⟩ : ℚ) (⟨7443307,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_179v (by simp) n796_8_179t10
private theorem n796_7_89j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59536119,209715200,by decide,by decide⟩ : ℚ) (⟨7443307,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_178j10 n796_8_179j10
private theorem n796_6_44j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨116261,409600,by decide,by decide⟩ : ℚ) (⟨7443307,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_88j10 n796_7_89j10
private theorem n796_8_180j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7443307,26214400,by decide,by decide⟩ : ℚ) (⟨476412531,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_180v (by simp) n796_8_180t10
private theorem n796_8_181j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨476412531,1677721600,by decide,by decide⟩ : ℚ) (⟨59556637,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_181v (by simp) n796_8_181t10
private theorem n796_7_90j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7443307,26214400,by decide,by decide⟩ : ℚ) (⟨59556637,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_180j10 n796_8_181j10
private theorem n796_8_182j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59556637,209715200,by decide,by decide⟩ : ℚ) (⟨476493337,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_182v (by simp) n796_8_182t10
private theorem n796_8_183j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨476493337,1677721600,by decide,by decide⟩ : ℚ) (⟨930729,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_183v (by simp) n796_8_183t10
private theorem n796_7_91j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59556637,209715200,by decide,by decide⟩ : ℚ) (⟨930729,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_182j10 n796_8_183j10
private theorem n796_6_45j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7443307,26214400,by decide,by decide⟩ : ℚ) (⟨930729,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_90j10 n796_7_91j10
private theorem n796_5_22j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨116261,409600,by decide,by decide⟩ : ℚ) (⟨930729,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_44j10 n796_6_45j10
private theorem n796_8_184j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨930729,3276800,by decide,by decide⟩ : ℚ) (⟨476572823,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_184v (by simp) n796_8_184t10
private theorem n796_8_185j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨476572823,1677721600,by decide,by decide⟩ : ℚ) (⟨59576507,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_185v (by simp) n796_8_185t10
private theorem n796_7_92j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨930729,3276800,by decide,by decide⟩ : ℚ) (⟨59576507,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_184j10 n796_8_185j10
private theorem n796_8_186j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59576507,209715200,by decide,by decide⟩ : ℚ) (⟨476650941,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_186v (by simp) n796_8_186t10
private theorem n796_8_187j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨476650941,1677721600,by decide,by decide⟩ : ℚ) (⟨7448273,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_187v (by simp) n796_8_187t10
private theorem n796_7_93j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59576507,209715200,by decide,by decide⟩ : ℚ) (⟨7448273,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_186j10 n796_8_187j10
private theorem n796_6_46j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨930729,3276800,by decide,by decide⟩ : ℚ) (⟨7448273,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_92j10 n796_7_93j10
private theorem n796_8_188j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7448273,26214400,by decide,by decide⟩ : ℚ) (⟨476727643,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_188v (by simp) n796_8_188t10
private theorem n796_8_189j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨476727643,1677721600,by decide,by decide⟩ : ℚ) (⟨59595681,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_8_189v (by simp) n796_8_189t10
private theorem n796_7_94j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7448273,26214400,by decide,by decide⟩ : ℚ) (⟨59595681,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_8_188j10 n796_8_189j10
private theorem n796_7_95j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59595681,209715200,by decide,by decide⟩ : ℚ) (⟨1819,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_95v (by simp) n796_7_95t10
private theorem n796_6_47j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7448273,26214400,by decide,by decide⟩ : ℚ) (⟨1819,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_94j10 n796_7_95j10
private theorem n796_5_23j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨930729,3276800,by decide,by decide⟩ : ℚ) (⟨1819,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_46j10 n796_6_47j10
private theorem n796_4_11j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨116261,409600,by decide,by decide⟩ : ℚ) (⟨1819,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_22j10 n796_5_23j10
private theorem n796_3_5j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14511,51200,by decide,by decide⟩ : ℚ) (⟨1819,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_4_10j10 n796_4_11j10
private theorem n796_2_2j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨113,400,by decide,by decide⟩ : ℚ) (⟨1819,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_3_4j10 n796_3_5j10
private theorem n796_7_96j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1819,6400,by decide,by decide⟩ : ℚ) (⟨59614111,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_96v (by simp) n796_7_96t10
private theorem n796_7_97j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59614111,209715200,by decide,by decide⟩ : ℚ) (⟨7452879,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_97v (by simp) n796_7_97t10
private theorem n796_6_48j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1819,6400,by decide,by decide⟩ : ℚ) (⟨7452879,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_96j10 n796_7_97j10
private theorem n796_7_98j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7452879,26214400,by decide,by decide⟩ : ℚ) (⟨59631749,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_98v (by simp) n796_7_98t10
private theorem n796_7_99j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59631749,209715200,by decide,by decide⟩ : ℚ) (⟨931879,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_99v (by simp) n796_7_99t10
private theorem n796_6_49j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7452879,26214400,by decide,by decide⟩ : ℚ) (⟨931879,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_98j10 n796_7_99j10
private theorem n796_5_24j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1819,6400,by decide,by decide⟩ : ℚ) (⟨931879,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_48j10 n796_6_49j10
private theorem n796_7_100j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨931879,3276800,by decide,by decide⟩ : ℚ) (⟨59648547,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_100v (by simp) n796_7_100t10
private theorem n796_7_101j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59648547,209715200,by decide,by decide⟩ : ℚ) (⟨7457077,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_101v (by simp) n796_7_101t10
private theorem n796_6_50j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨931879,3276800,by decide,by decide⟩ : ℚ) (⟨7457077,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_100j10 n796_7_101j10
private theorem n796_7_102j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7457077,26214400,by decide,by decide⟩ : ℚ) (⟨59664457,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_102v (by simp) n796_7_102t10
private theorem n796_7_103j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59664457,209715200,by decide,by decide⟩ : ℚ) (⟨116547,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_103v (by simp) n796_7_103t10
private theorem n796_6_51j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7457077,26214400,by decide,by decide⟩ : ℚ) (⟨116547,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_102j10 n796_7_103j10
private theorem n796_5_25j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨931879,3276800,by decide,by decide⟩ : ℚ) (⟨116547,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_50j10 n796_6_51j10
private theorem n796_4_12j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1819,6400,by decide,by decide⟩ : ℚ) (⟨116547,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_24j10 n796_5_25j10
private theorem n796_7_104j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨116547,409600,by decide,by decide⟩ : ℚ) (⟨59679431,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_104v (by simp) n796_7_104t10
private theorem n796_7_105j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59679431,209715200,by decide,by decide⟩ : ℚ) (⟨7460819,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_105v (by simp) n796_7_105t10
private theorem n796_6_52j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨116547,409600,by decide,by decide⟩ : ℚ) (⟨7460819,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_104j10 n796_7_105j10
private theorem n796_7_106j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7460819,26214400,by decide,by decide⟩ : ℚ) (⟨59693421,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_106v (by simp) n796_7_106t10
private theorem n796_7_107j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨59693421,209715200,by decide,by decide⟩ : ℚ) (⟨932813,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_7_107v (by simp) n796_7_107t10
private theorem n796_6_53j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7460819,26214400,by decide,by decide⟩ : ℚ) (⟨932813,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_7_106j10 n796_7_107j10
private theorem n796_5_26j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨116547,409600,by decide,by decide⟩ : ℚ) (⟨932813,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_52j10 n796_6_53j10
private theorem n796_6_54j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨932813,3276800,by decide,by decide⟩ : ℚ) (⟨7464057,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_6_54v (by simp) n796_6_54t10
private theorem n796_6_55j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7464057,26214400,by decide,by decide⟩ : ℚ) (⟨14581,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_6_55v (by simp) n796_6_55t10
private theorem n796_5_27j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨932813,3276800,by decide,by decide⟩ : ℚ) (⟨14581,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_54j10 n796_6_55j10
private theorem n796_4_13j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨116547,409600,by decide,by decide⟩ : ℚ) (⟨14581,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_26j10 n796_5_27j10
private theorem n796_3_6j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1819,6400,by decide,by decide⟩ : ℚ) (⟨14581,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_4_12j10 n796_4_13j10
private theorem n796_6_56j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14581,51200,by decide,by decide⟩ : ℚ) (⟨7466743,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_6_56v (by simp) n796_6_56t10
private theorem n796_6_57j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7466743,26214400,by decide,by decide⟩ : ℚ) (⟨933483,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_6_57v (by simp) n796_6_57t10
private theorem n796_5_28j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14581,51200,by decide,by decide⟩ : ℚ) (⟨933483,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_6_56j10 n796_6_57j10
private theorem n796_5_29j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨933483,3276800,by decide,by decide⟩ : ℚ) (⟨116713,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_5_29v (by simp) n796_5_29t10
private theorem n796_4_14j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14581,51200,by decide,by decide⟩ : ℚ) (⟨116713,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_5_28j10 n796_5_29j10
private theorem n796_4_15j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨116713,409600,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n796_4_15v (by simp) n796_4_15t10
private theorem n796_3_7j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨14581,51200,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_4_14j10 n796_4_15j10
private theorem n796_2_3j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨1819,6400,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_3_6j10 n796_3_7j10
private theorem n796_1_1j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨113,400,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_2_2j10 n796_2_3j10
private theorem n796_0_0j5 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n796_1_0j5 n796_1_1j5
private theorem n796_0_0j6 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n796_1_0j6 n796_1_1j6
private theorem n796_0_0j10 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n796_1_0j10 n796_1_1j10
private theorem n796_0_0j4 : SpanFeatureComponent (atomOwner ⟨796,by decide⟩) 56 (⟨7,25,by decide,by decide⟩ : ℚ) (⟨57,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion63.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue796_valid endpointValue797_valid endpointPass796_4
theorem atomReplay796 : Numerics.SpanFeatureBounds (atomOwner ⟨796,by decide⟩) (atomSpan ⟨796,by decide⟩) (atomLeft ⟨796,by decide⟩) (atomRight ⟨796,by decide⟩) := by
  have hs : atomSpan ⟨796,by decide⟩ = 56 := by decide +kernel
  have hl : atomLeft ⟨796,by decide⟩ = (⟨7,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨796,by decide⟩ = (⟨57,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n796_0_0j0
  · exact n796_0_0j1
  · exact n796_0_0j2
  · exact n796_0_0j3
  · exact n796_0_0j4
  · exact n796_0_0j5
  · exact n796_0_0j6
  · exact n796_0_0j7
  · exact n796_0_0j8
  · exact n796_0_0j9
  · exact n796_0_0j10
private theorem n797_0_0j0 : SpanFeatureComponent (atomOwner ⟨797,by decide⟩) 57 (⟨57,200,by decide,by decide⟩ : ℚ) (⟨773,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n797_0_0v (by simp) n797_0_0t0
private theorem n797_0_0j1 : SpanFeatureComponent (atomOwner ⟨797,by decide⟩) 57 (⟨57,200,by decide,by decide⟩ : ℚ) (⟨773,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n797_0_0v (by simp) n797_0_0t1
private theorem n797_0_0j2 : SpanFeatureComponent (atomOwner ⟨797,by decide⟩) 57 (⟨57,200,by decide,by decide⟩ : ℚ) (⟨773,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n797_0_0v (by simp) n797_0_0t2
private theorem n797_0_0j3 : SpanFeatureComponent (atomOwner ⟨797,by decide⟩) 57 (⟨57,200,by decide,by decide⟩ : ℚ) (⟨773,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n797_0_0v (by simp) n797_0_0t3
private theorem n797_0_0j5 : SpanFeatureComponent (atomOwner ⟨797,by decide⟩) 57 (⟨57,200,by decide,by decide⟩ : ℚ) (⟨773,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n797_0_0v (by simp) n797_0_0t5
private theorem n797_0_0j6 : SpanFeatureComponent (atomOwner ⟨797,by decide⟩) 57 (⟨57,200,by decide,by decide⟩ : ℚ) (⟨773,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes57) n797_0_0v (fun _ => activeSpan57) n797_0_0t6
private theorem n797_0_0j7 : SpanFeatureComponent (atomOwner ⟨797,by decide⟩) 57 (⟨57,200,by decide,by decide⟩ : ℚ) (⟨773,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n797_0_0v (by simp) n797_0_0t7
private theorem n797_0_0j8 : SpanFeatureComponent (atomOwner ⟨797,by decide⟩) 57 (⟨57,200,by decide,by decide⟩ : ℚ) (⟨773,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n797_0_0v (by simp) n797_0_0t8
private theorem n797_0_0j9 : SpanFeatureComponent (atomOwner ⟨797,by decide⟩) 57 (⟨57,200,by decide,by decide⟩ : ℚ) (⟨773,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n797_0_0v (by simp) n797_0_0t9
private theorem n797_0_0j4 : SpanFeatureComponent (atomOwner ⟨797,by decide⟩) 57 (⟨57,200,by decide,by decide⟩ : ℚ) (⟨773,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion64.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue797_valid endpointValue798_valid endpointPass797_4
private theorem n797_0_0j10 : SpanFeatureComponent (atomOwner ⟨797,by decide⟩) 57 (⟨57,200,by decide,by decide⟩ : ℚ) (⟨773,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion284.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue797_valid endpointValue798_valid endpointPass797_10
theorem atomReplay797 : Numerics.SpanFeatureBounds (atomOwner ⟨797,by decide⟩) (atomSpan ⟨797,by decide⟩) (atomLeft ⟨797,by decide⟩) (atomRight ⟨797,by decide⟩) := by
  have hs : atomSpan ⟨797,by decide⟩ = 57 := by decide +kernel
  have hl : atomLeft ⟨797,by decide⟩ = (⟨57,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨797,by decide⟩ = (⟨773,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n797_0_0j0
  · exact n797_0_0j1
  · exact n797_0_0j2
  · exact n797_0_0j3
  · exact n797_0_0j4
  · exact n797_0_0j5
  · exact n797_0_0j6
  · exact n797_0_0j7
  · exact n797_0_0j8
  · exact n797_0_0j9
  · exact n797_0_0j10
private theorem n798_0_0j0 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨29,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n798_0_0v (by simp) n798_0_0t0
private theorem n798_0_0j1 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨29,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n798_0_0v (by simp) n798_0_0t1
private theorem n798_0_0j2 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨29,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n798_0_0v (by simp) n798_0_0t2
private theorem n798_0_0j3 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨29,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n798_0_0v (by simp) n798_0_0t3
private theorem n798_0_0j7 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨29,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n798_0_0v (by simp) n798_0_0t7
private theorem n798_0_0j8 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨29,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n798_0_0v (by simp) n798_0_0t8
private theorem n798_0_0j9 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨29,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n798_0_0v (by simp) n798_0_0t9
private theorem n798_2_0j6 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨23,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes57) n798_2_0v (fun _ => activeSpan57) n798_2_0t6
private theorem n798_4_0j5 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨14673,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n798_4_0v (by simp) n798_4_0t5
private theorem n798_4_1j5 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨14673,51200,by decide,by decide⟩ : ℚ) (⟨49573,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n798_4_1v (by simp) n798_4_1t5
private theorem n798_3_0j5 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨49573,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n798_4_0j5 n798_4_1j5
private theorem n798_3_1j5 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨49573,172800,by decide,by decide⟩ : ℚ) (⟨23,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n798_3_1v (by simp) n798_3_1t5
private theorem n798_2_0j5 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨23,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n798_3_0j5 n798_3_1j5
private theorem n798_2_1j5 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨23,80,by decide,by decide⟩ : ℚ) (⟨1559,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n798_2_1v (by simp) n798_2_1t5
private theorem n798_2_1j6 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨23,80,by decide,by decide⟩ : ℚ) (⟨1559,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes57) n798_2_1v (fun _ => activeSpan57) n798_2_1t6
private theorem n798_1_0j5 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨1559,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n798_2_0j5 n798_2_1j5
private theorem n798_1_0j6 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨1559,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n798_2_0j6 n798_2_1j6
private theorem n798_1_1j5 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨1559,5400,by decide,by decide⟩ : ℚ) (⟨29,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n798_1_1v (by simp) n798_1_1t5
private theorem n798_2_2j6 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨1559,5400,by decide,by decide⟩ : ℚ) (⟨391,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes57) n798_2_2v (fun _ => activeSpan57) n798_2_2t6
private theorem n798_2_3j6 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨391,1350,by decide,by decide⟩ : ℚ) (⟨29,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes57) n798_2_3v (fun _ => activeSpan57) n798_2_3t6
private theorem n798_1_1j6 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨1559,5400,by decide,by decide⟩ : ℚ) (⟨29,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n798_2_2j6 n798_2_3j6
private theorem n798_0_0j5 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨29,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n798_1_0j5 n798_1_1j5
private theorem n798_0_0j6 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨29,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n798_1_0j6 n798_1_1j6
private theorem n798_0_0j4 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨29,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion64.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue798_valid endpointValue799_valid endpointPass798_4
private theorem n798_0_0j10 : SpanFeatureComponent (atomOwner ⟨798,by decide⟩) 57 (⟨773,2700,by decide,by decide⟩ : ℚ) (⟨29,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion284.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue798_valid endpointValue799_valid endpointPass798_10
theorem atomReplay798 : Numerics.SpanFeatureBounds (atomOwner ⟨798,by decide⟩) (atomSpan ⟨798,by decide⟩) (atomLeft ⟨798,by decide⟩) (atomRight ⟨798,by decide⟩) := by
  have hs : atomSpan ⟨798,by decide⟩ = 57 := by decide +kernel
  have hl : atomLeft ⟨798,by decide⟩ = (⟨773,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨798,by decide⟩ = (⟨29,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n798_0_0j0
  · exact n798_0_0j1
  · exact n798_0_0j2
  · exact n798_0_0j3
  · exact n798_0_0j4
  · exact n798_0_0j5
  · exact n798_0_0j6
  · exact n798_0_0j7
  · exact n798_0_0j8
  · exact n798_0_0j9
  · exact n798_0_0j10
private theorem n799_0_0j0 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨793,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n799_0_0v (by simp) n799_0_0t0
private theorem n799_0_0j1 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨793,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n799_0_0v (by simp) n799_0_0t1
private theorem n799_0_0j2 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨793,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n799_0_0v (by simp) n799_0_0t2
private theorem n799_0_0j3 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨793,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n799_0_0v (by simp) n799_0_0t3
private theorem n799_0_0j7 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨793,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n799_0_0v (by simp) n799_0_0t7
private theorem n799_0_0j8 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨793,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n799_0_0v (by simp) n799_0_0t8
private theorem n799_0_0j9 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨793,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n799_0_0v (by simp) n799_0_0t9
private theorem n799_2_0j6 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨196,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes58) n799_2_0v (fun _ => activeSpan58) n799_2_0t6
private theorem n799_3_0j5 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨50129,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n799_3_0v (by simp) n799_3_0t5
private theorem n799_3_1j5 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨50129,172800,by decide,by decide⟩ : ℚ) (⟨196,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n799_3_1v (by simp) n799_3_1t5
private theorem n799_2_0j5 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨196,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n799_3_0j5 n799_3_1j5
private theorem n799_2_1j5 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨196,675,by decide,by decide⟩ : ℚ) (⟨1573,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n799_2_1v (by simp) n799_2_1t5
private theorem n799_2_1j6 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨196,675,by decide,by decide⟩ : ℚ) (⟨1573,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes58) n799_2_1v (fun _ => activeSpan58) n799_2_1t6
private theorem n799_1_0j5 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨1573,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n799_2_0j5 n799_2_1j5
private theorem n799_1_0j6 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨1573,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n799_2_0j6 n799_2_1j6
private theorem n799_1_1j5 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨1573,5400,by decide,by decide⟩ : ℚ) (⟨793,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n799_1_1v (by simp) n799_1_1t5
private theorem n799_1_1j6 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨1573,5400,by decide,by decide⟩ : ℚ) (⟨793,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes58) n799_1_1v (fun _ => activeSpan58) n799_1_1t6
private theorem n799_0_0j5 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨793,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n799_1_0j5 n799_1_1j5
private theorem n799_0_0j6 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨793,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n799_1_0j6 n799_1_1j6
private theorem n799_0_0j4 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨793,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion65.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue799_valid endpointValue800_valid endpointPass799_4
private theorem n799_0_0j10 : SpanFeatureComponent (atomOwner ⟨799,by decide⟩) 58 (⟨29,100,by decide,by decide⟩ : ℚ) (⟨793,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion285.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue799_valid endpointValue800_valid endpointPass799_10
theorem atomReplay799 : Numerics.SpanFeatureBounds (atomOwner ⟨799,by decide⟩) (atomSpan ⟨799,by decide⟩) (atomLeft ⟨799,by decide⟩) (atomRight ⟨799,by decide⟩) := by
  have hs : atomSpan ⟨799,by decide⟩ = 58 := by decide +kernel
  have hl : atomLeft ⟨799,by decide⟩ = (⟨29,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨799,by decide⟩ = (⟨793,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n799_0_0j0
  · exact n799_0_0j1
  · exact n799_0_0j2
  · exact n799_0_0j3
  · exact n799_0_0j4
  · exact n799_0_0j5
  · exact n799_0_0j6
  · exact n799_0_0j7
  · exact n799_0_0j8
  · exact n799_0_0j9
  · exact n799_0_0j10

theorem replayPart24 : CoversIndices AtomReplayed 768 800 := by
  refine coversIndices_of_fin (P := AtomReplayed) 768 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay768
  · intro h
    exact atomReplay769
  · intro h
    exact atomReplay770
  · intro h
    exact atomReplay771
  · intro h
    exact atomReplay772
  · intro h
    exact atomReplay773
  · intro h
    exact atomReplay774
  · intro h
    exact atomReplay775
  · intro h
    exact atomReplay776
  · intro h
    exact atomReplay777
  · intro h
    exact atomReplay778
  · intro h
    exact atomReplay779
  · intro h
    exact atomReplay780
  · intro h
    exact atomReplay781
  · intro h
    exact atomReplay782
  · intro h
    exact atomReplay783
  · intro h
    exact atomReplay784
  · intro h
    exact atomReplay785
  · intro h
    exact atomReplay786
  · intro h
    exact atomReplay787
  · intro h
    exact atomReplay788
  · intro h
    exact atomReplay789
  · intro h
    exact atomReplay790
  · intro h
    exact atomReplay791
  · intro h
    exact atomReplay792
  · intro h
    exact atomReplay793
  · intro h
    exact atomReplay794
  · intro h
    exact atomReplay795
  · intro h
    exact atomReplay796
  · intro h
    exact atomReplay797
  · intro h
    exact atomReplay798
  · intro h
    exact atomReplay799
end Frankl.CertificateFeature
