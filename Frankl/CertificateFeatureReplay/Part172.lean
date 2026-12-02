import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part172
import Frankl.CertificateFeatureReplay.Part170
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5504_0_0j0 : SpanFeatureComponent (atomOwner ⟨5504,by decide⟩) 129 (⟨129,200,by decide,by decide⟩ : ℚ) (⟨1426651,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5504_0_0v (by simp) n5504_0_0t0
private theorem n5504_0_0j1 : SpanFeatureComponent (atomOwner ⟨5504,by decide⟩) 129 (⟨129,200,by decide,by decide⟩ : ℚ) (⟨1426651,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5504_0_0v (by simp) n5504_0_0t1
private theorem n5504_0_0j2 : SpanFeatureComponent (atomOwner ⟨5504,by decide⟩) 129 (⟨129,200,by decide,by decide⟩ : ℚ) (⟨1426651,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5504_0_0v (by simp) n5504_0_0t2
private theorem n5504_0_0j3 : SpanFeatureComponent (atomOwner ⟨5504,by decide⟩) 129 (⟨129,200,by decide,by decide⟩ : ℚ) (⟨1426651,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5504_0_0v (by simp) n5504_0_0t3
private theorem n5504_0_0j5 : SpanFeatureComponent (atomOwner ⟨5504,by decide⟩) 129 (⟨129,200,by decide,by decide⟩ : ℚ) (⟨1426651,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5504_0_0v (by simp) n5504_0_0t5
private theorem n5504_0_0j6 : SpanFeatureComponent (atomOwner ⟨5504,by decide⟩) 129 (⟨129,200,by decide,by decide⟩ : ℚ) (⟨1426651,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5504_0_0v (fun _ => activeSpan129) n5504_0_0t6
private theorem n5504_0_0j7 : SpanFeatureComponent (atomOwner ⟨5504,by decide⟩) 129 (⟨129,200,by decide,by decide⟩ : ℚ) (⟨1426651,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5504_0_0v (by simp) n5504_0_0t7
private theorem n5504_0_0j8 : SpanFeatureComponent (atomOwner ⟨5504,by decide⟩) 129 (⟨129,200,by decide,by decide⟩ : ℚ) (⟨1426651,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5504_0_0v (by simp) n5504_0_0t8
private theorem n5504_0_0j9 : SpanFeatureComponent (atomOwner ⟨5504,by decide⟩) 129 (⟨129,200,by decide,by decide⟩ : ℚ) (⟨1426651,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5504_0_0v (by simp) n5504_0_0t9
private theorem n5504_0_0j4 : SpanFeatureComponent (atomOwner ⟨5504,by decide⟩) 129 (⟨129,200,by decide,by decide⟩ : ℚ) (⟨1426651,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5504_valid endpointValue5505_valid endpointPass5504_4
private theorem n5504_0_0j10 : SpanFeatureComponent (atomOwner ⟨5504,by decide⟩) 129 (⟨129,200,by decide,by decide⟩ : ℚ) (⟨1426651,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5504_valid endpointValue5505_valid endpointPass5504_10
theorem atomReplay5504 : Numerics.SpanFeatureBounds (atomOwner ⟨5504,by decide⟩) (atomSpan ⟨5504,by decide⟩) (atomLeft ⟨5504,by decide⟩) (atomRight ⟨5504,by decide⟩) := by
  have hs : atomSpan ⟨5504,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5504,by decide⟩ = (⟨129,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5504,by decide⟩ = (⟨1426651,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5504_0_0j0
  · exact n5504_0_0j1
  · exact n5504_0_0j2
  · exact n5504_0_0j3
  · exact n5504_0_0j4
  · exact n5504_0_0j5
  · exact n5504_0_0j6
  · exact n5504_0_0j7
  · exact n5504_0_0j8
  · exact n5504_0_0j9
  · exact n5504_0_0j10
private theorem n5505_0_0j0 : SpanFeatureComponent (atomOwner ⟨5505,by decide⟩) 129 (⟨1426651,2211840,by decide,by decide⟩ : ℚ) (⟨2113583,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5505_0_0v (by simp) n5505_0_0t0
private theorem n5505_0_0j1 : SpanFeatureComponent (atomOwner ⟨5505,by decide⟩) 129 (⟨1426651,2211840,by decide,by decide⟩ : ℚ) (⟨2113583,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5505_0_0v (by simp) n5505_0_0t1
private theorem n5505_0_0j2 : SpanFeatureComponent (atomOwner ⟨5505,by decide⟩) 129 (⟨1426651,2211840,by decide,by decide⟩ : ℚ) (⟨2113583,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5505_0_0v (by simp) n5505_0_0t2
private theorem n5505_0_0j3 : SpanFeatureComponent (atomOwner ⟨5505,by decide⟩) 129 (⟨1426651,2211840,by decide,by decide⟩ : ℚ) (⟨2113583,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5505_0_0v (by simp) n5505_0_0t3
private theorem n5505_0_0j5 : SpanFeatureComponent (atomOwner ⟨5505,by decide⟩) 129 (⟨1426651,2211840,by decide,by decide⟩ : ℚ) (⟨2113583,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5505_0_0v (by simp) n5505_0_0t5
private theorem n5505_0_0j6 : SpanFeatureComponent (atomOwner ⟨5505,by decide⟩) 129 (⟨1426651,2211840,by decide,by decide⟩ : ℚ) (⟨2113583,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5505_0_0v (fun _ => activeSpan129) n5505_0_0t6
private theorem n5505_0_0j7 : SpanFeatureComponent (atomOwner ⟨5505,by decide⟩) 129 (⟨1426651,2211840,by decide,by decide⟩ : ℚ) (⟨2113583,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5505_0_0v (by simp) n5505_0_0t7
private theorem n5505_0_0j8 : SpanFeatureComponent (atomOwner ⟨5505,by decide⟩) 129 (⟨1426651,2211840,by decide,by decide⟩ : ℚ) (⟨2113583,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5505_0_0v (by simp) n5505_0_0t8
private theorem n5505_0_0j9 : SpanFeatureComponent (atomOwner ⟨5505,by decide⟩) 129 (⟨1426651,2211840,by decide,by decide⟩ : ℚ) (⟨2113583,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5505_0_0v (by simp) n5505_0_0t9
private theorem n5505_0_0j4 : SpanFeatureComponent (atomOwner ⟨5505,by decide⟩) 129 (⟨1426651,2211840,by decide,by decide⟩ : ℚ) (⟨2113583,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5505_valid endpointValue5506_valid endpointPass5505_4
private theorem n5505_0_0j10 : SpanFeatureComponent (atomOwner ⟨5505,by decide⟩) 129 (⟨1426651,2211840,by decide,by decide⟩ : ℚ) (⟨2113583,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5505_valid endpointValue5506_valid endpointPass5505_10
theorem atomReplay5505 : Numerics.SpanFeatureBounds (atomOwner ⟨5505,by decide⟩) (atomSpan ⟨5505,by decide⟩) (atomLeft ⟨5505,by decide⟩) (atomRight ⟨5505,by decide⟩) := by
  have hs : atomSpan ⟨5505,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5505,by decide⟩ = (⟨1426651,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5505,by decide⟩ = (⟨2113583,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5505_0_0j0
  · exact n5505_0_0j1
  · exact n5505_0_0j2
  · exact n5505_0_0j3
  · exact n5505_0_0j4
  · exact n5505_0_0j5
  · exact n5505_0_0j6
  · exact n5505_0_0j7
  · exact n5505_0_0j8
  · exact n5505_0_0j9
  · exact n5505_0_0j10
private theorem n5506_0_0j0 : SpanFeatureComponent (atomOwner ⟨5506,by decide⟩) 129 (⟨2113583,3276800,by decide,by decide⟩ : ℚ) (⟨91307509,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5506_0_0v (by simp) n5506_0_0t0
private theorem n5506_0_0j1 : SpanFeatureComponent (atomOwner ⟨5506,by decide⟩) 129 (⟨2113583,3276800,by decide,by decide⟩ : ℚ) (⟨91307509,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5506_0_0v (by simp) n5506_0_0t1
private theorem n5506_0_0j2 : SpanFeatureComponent (atomOwner ⟨5506,by decide⟩) 129 (⟨2113583,3276800,by decide,by decide⟩ : ℚ) (⟨91307509,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5506_0_0v (by simp) n5506_0_0t2
private theorem n5506_0_0j3 : SpanFeatureComponent (atomOwner ⟨5506,by decide⟩) 129 (⟨2113583,3276800,by decide,by decide⟩ : ℚ) (⟨91307509,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5506_0_0v (by simp) n5506_0_0t3
private theorem n5506_0_0j5 : SpanFeatureComponent (atomOwner ⟨5506,by decide⟩) 129 (⟨2113583,3276800,by decide,by decide⟩ : ℚ) (⟨91307509,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5506_0_0v (by simp) n5506_0_0t5
private theorem n5506_0_0j6 : SpanFeatureComponent (atomOwner ⟨5506,by decide⟩) 129 (⟨2113583,3276800,by decide,by decide⟩ : ℚ) (⟨91307509,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5506_0_0v (fun _ => activeSpan129) n5506_0_0t6
private theorem n5506_0_0j7 : SpanFeatureComponent (atomOwner ⟨5506,by decide⟩) 129 (⟨2113583,3276800,by decide,by decide⟩ : ℚ) (⟨91307509,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5506_0_0v (by simp) n5506_0_0t7
private theorem n5506_0_0j8 : SpanFeatureComponent (atomOwner ⟨5506,by decide⟩) 129 (⟨2113583,3276800,by decide,by decide⟩ : ℚ) (⟨91307509,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5506_0_0v (by simp) n5506_0_0t8
private theorem n5506_0_0j9 : SpanFeatureComponent (atomOwner ⟨5506,by decide⟩) 129 (⟨2113583,3276800,by decide,by decide⟩ : ℚ) (⟨91307509,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5506_0_0v (by simp) n5506_0_0t9
private theorem n5506_0_0j4 : SpanFeatureComponent (atomOwner ⟨5506,by decide⟩) 129 (⟨2113583,3276800,by decide,by decide⟩ : ℚ) (⟨91307509,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5506_valid endpointValue5507_valid endpointPass5506_4
private theorem n5506_0_0j10 : SpanFeatureComponent (atomOwner ⟨5506,by decide⟩) 129 (⟨2113583,3276800,by decide,by decide⟩ : ℚ) (⟨91307509,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5506_valid endpointValue5507_valid endpointPass5506_10
theorem atomReplay5506 : Numerics.SpanFeatureBounds (atomOwner ⟨5506,by decide⟩) (atomSpan ⟨5506,by decide⟩) (atomLeft ⟨5506,by decide⟩) (atomRight ⟨5506,by decide⟩) := by
  have hs : atomSpan ⟨5506,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5506,by decide⟩ = (⟨2113583,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5506,by decide⟩ = (⟨91307509,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5506_0_0j0
  · exact n5506_0_0j1
  · exact n5506_0_0j2
  · exact n5506_0_0j3
  · exact n5506_0_0j4
  · exact n5506_0_0j5
  · exact n5506_0_0j6
  · exact n5506_0_0j7
  · exact n5506_0_0j8
  · exact n5506_0_0j9
  · exact n5506_0_0j10
private theorem n5507_0_0j0 : SpanFeatureComponent (atomOwner ⟨5507,by decide⟩) 129 (⟨91307509,141557760,by decide,by decide⟩ : ℚ) (⟨891683,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5507_0_0v (by simp) n5507_0_0t0
private theorem n5507_0_0j1 : SpanFeatureComponent (atomOwner ⟨5507,by decide⟩) 129 (⟨91307509,141557760,by decide,by decide⟩ : ℚ) (⟨891683,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5507_0_0v (by simp) n5507_0_0t1
private theorem n5507_0_0j2 : SpanFeatureComponent (atomOwner ⟨5507,by decide⟩) 129 (⟨91307509,141557760,by decide,by decide⟩ : ℚ) (⟨891683,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5507_0_0v (by simp) n5507_0_0t2
private theorem n5507_0_0j3 : SpanFeatureComponent (atomOwner ⟨5507,by decide⟩) 129 (⟨91307509,141557760,by decide,by decide⟩ : ℚ) (⟨891683,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5507_0_0v (by simp) n5507_0_0t3
private theorem n5507_0_0j5 : SpanFeatureComponent (atomOwner ⟨5507,by decide⟩) 129 (⟨91307509,141557760,by decide,by decide⟩ : ℚ) (⟨891683,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5507_0_0v (by simp) n5507_0_0t5
private theorem n5507_0_0j6 : SpanFeatureComponent (atomOwner ⟨5507,by decide⟩) 129 (⟨91307509,141557760,by decide,by decide⟩ : ℚ) (⟨891683,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5507_0_0v (fun _ => activeSpan129) n5507_0_0t6
private theorem n5507_0_0j7 : SpanFeatureComponent (atomOwner ⟨5507,by decide⟩) 129 (⟨91307509,141557760,by decide,by decide⟩ : ℚ) (⟨891683,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5507_0_0v (by simp) n5507_0_0t7
private theorem n5507_0_0j8 : SpanFeatureComponent (atomOwner ⟨5507,by decide⟩) 129 (⟨91307509,141557760,by decide,by decide⟩ : ℚ) (⟨891683,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5507_0_0v (by simp) n5507_0_0t8
private theorem n5507_0_0j9 : SpanFeatureComponent (atomOwner ⟨5507,by decide⟩) 129 (⟨91307509,141557760,by decide,by decide⟩ : ℚ) (⟨891683,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5507_0_0v (by simp) n5507_0_0t9
private theorem n5507_0_0j4 : SpanFeatureComponent (atomOwner ⟨5507,by decide⟩) 129 (⟨91307509,141557760,by decide,by decide⟩ : ℚ) (⟨891683,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5507_valid endpointValue5508_valid endpointPass5507_4
private theorem n5507_0_0j10 : SpanFeatureComponent (atomOwner ⟨5507,by decide⟩) 129 (⟨91307509,141557760,by decide,by decide⟩ : ℚ) (⟨891683,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5507_valid endpointValue5508_valid endpointPass5507_10
theorem atomReplay5507 : Numerics.SpanFeatureBounds (atomOwner ⟨5507,by decide⟩) (atomSpan ⟨5507,by decide⟩) (atomLeft ⟨5507,by decide⟩) (atomRight ⟨5507,by decide⟩) := by
  have hs : atomSpan ⟨5507,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5507,by decide⟩ = (⟨91307509,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5507,by decide⟩ = (⟨891683,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5507_0_0j0
  · exact n5507_0_0j1
  · exact n5507_0_0j2
  · exact n5507_0_0j3
  · exact n5507_0_0j4
  · exact n5507_0_0j5
  · exact n5507_0_0j6
  · exact n5507_0_0j7
  · exact n5507_0_0j8
  · exact n5507_0_0j9
  · exact n5507_0_0j10
private theorem n5508_0_0j0 : SpanFeatureComponent (atomOwner ⟨5508,by decide⟩) 129 (⟨891683,1382400,by decide,by decide⟩ : ℚ) (⟨676365,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5508_0_0v (by simp) n5508_0_0t0
private theorem n5508_0_0j1 : SpanFeatureComponent (atomOwner ⟨5508,by decide⟩) 129 (⟨891683,1382400,by decide,by decide⟩ : ℚ) (⟨676365,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5508_0_0v (by simp) n5508_0_0t1
private theorem n5508_0_0j2 : SpanFeatureComponent (atomOwner ⟨5508,by decide⟩) 129 (⟨891683,1382400,by decide,by decide⟩ : ℚ) (⟨676365,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5508_0_0v (by simp) n5508_0_0t2
private theorem n5508_0_0j3 : SpanFeatureComponent (atomOwner ⟨5508,by decide⟩) 129 (⟨891683,1382400,by decide,by decide⟩ : ℚ) (⟨676365,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5508_0_0v (by simp) n5508_0_0t3
private theorem n5508_0_0j5 : SpanFeatureComponent (atomOwner ⟨5508,by decide⟩) 129 (⟨891683,1382400,by decide,by decide⟩ : ℚ) (⟨676365,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5508_0_0v (by simp) n5508_0_0t5
private theorem n5508_0_0j6 : SpanFeatureComponent (atomOwner ⟨5508,by decide⟩) 129 (⟨891683,1382400,by decide,by decide⟩ : ℚ) (⟨676365,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5508_0_0v (fun _ => activeSpan129) n5508_0_0t6
private theorem n5508_0_0j7 : SpanFeatureComponent (atomOwner ⟨5508,by decide⟩) 129 (⟨891683,1382400,by decide,by decide⟩ : ℚ) (⟨676365,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5508_0_0v (by simp) n5508_0_0t7
private theorem n5508_0_0j8 : SpanFeatureComponent (atomOwner ⟨5508,by decide⟩) 129 (⟨891683,1382400,by decide,by decide⟩ : ℚ) (⟨676365,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5508_0_0v (by simp) n5508_0_0t8
private theorem n5508_0_0j9 : SpanFeatureComponent (atomOwner ⟨5508,by decide⟩) 129 (⟨891683,1382400,by decide,by decide⟩ : ℚ) (⟨676365,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5508_0_0v (by simp) n5508_0_0t9
private theorem n5508_0_0j4 : SpanFeatureComponent (atomOwner ⟨5508,by decide⟩) 129 (⟨891683,1382400,by decide,by decide⟩ : ℚ) (⟨676365,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5508_valid endpointValue5509_valid endpointPass5508_4
private theorem n5508_0_0j10 : SpanFeatureComponent (atomOwner ⟨5508,by decide⟩) 129 (⟨891683,1382400,by decide,by decide⟩ : ℚ) (⟨676365,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5508_valid endpointValue5509_valid endpointPass5508_10
theorem atomReplay5508 : Numerics.SpanFeatureBounds (atomOwner ⟨5508,by decide⟩) (atomSpan ⟨5508,by decide⟩) (atomLeft ⟨5508,by decide⟩) (atomRight ⟨5508,by decide⟩) := by
  have hs : atomSpan ⟨5508,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5508,by decide⟩ = (⟨891683,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5508,by decide⟩ = (⟨676365,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5508_0_0j0
  · exact n5508_0_0j1
  · exact n5508_0_0j2
  · exact n5508_0_0j3
  · exact n5508_0_0j4
  · exact n5508_0_0j5
  · exact n5508_0_0j6
  · exact n5508_0_0j7
  · exact n5508_0_0j8
  · exact n5508_0_0j9
  · exact n5508_0_0j10
private theorem n5509_0_0j0 : SpanFeatureComponent (atomOwner ⟨5509,by decide⟩) 129 (⟨676365,1048576,by decide,by decide⟩ : ℚ) (⟨57068947,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5509_0_0v (by simp) n5509_0_0t0
private theorem n5509_0_0j1 : SpanFeatureComponent (atomOwner ⟨5509,by decide⟩) 129 (⟨676365,1048576,by decide,by decide⟩ : ℚ) (⟨57068947,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5509_0_0v (by simp) n5509_0_0t1
private theorem n5509_0_0j2 : SpanFeatureComponent (atomOwner ⟨5509,by decide⟩) 129 (⟨676365,1048576,by decide,by decide⟩ : ℚ) (⟨57068947,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5509_0_0v (by simp) n5509_0_0t2
private theorem n5509_0_0j3 : SpanFeatureComponent (atomOwner ⟨5509,by decide⟩) 129 (⟨676365,1048576,by decide,by decide⟩ : ℚ) (⟨57068947,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5509_0_0v (by simp) n5509_0_0t3
private theorem n5509_0_0j5 : SpanFeatureComponent (atomOwner ⟨5509,by decide⟩) 129 (⟨676365,1048576,by decide,by decide⟩ : ℚ) (⟨57068947,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5509_0_0v (by simp) n5509_0_0t5
private theorem n5509_0_0j6 : SpanFeatureComponent (atomOwner ⟨5509,by decide⟩) 129 (⟨676365,1048576,by decide,by decide⟩ : ℚ) (⟨57068947,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5509_0_0v (fun _ => activeSpan129) n5509_0_0t6
private theorem n5509_0_0j7 : SpanFeatureComponent (atomOwner ⟨5509,by decide⟩) 129 (⟨676365,1048576,by decide,by decide⟩ : ℚ) (⟨57068947,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5509_0_0v (by simp) n5509_0_0t7
private theorem n5509_0_0j8 : SpanFeatureComponent (atomOwner ⟨5509,by decide⟩) 129 (⟨676365,1048576,by decide,by decide⟩ : ℚ) (⟨57068947,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5509_0_0v (by simp) n5509_0_0t8
private theorem n5509_0_0j9 : SpanFeatureComponent (atomOwner ⟨5509,by decide⟩) 129 (⟨676365,1048576,by decide,by decide⟩ : ℚ) (⟨57068947,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5509_0_0v (by simp) n5509_0_0t9
private theorem n5509_0_0j4 : SpanFeatureComponent (atomOwner ⟨5509,by decide⟩) 129 (⟨676365,1048576,by decide,by decide⟩ : ℚ) (⟨57068947,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5509_valid endpointValue5510_valid endpointPass5509_4
private theorem n5509_0_0j10 : SpanFeatureComponent (atomOwner ⟨5509,by decide⟩) 129 (⟨676365,1048576,by decide,by decide⟩ : ℚ) (⟨57068947,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5509_valid endpointValue5510_valid endpointPass5509_10
theorem atomReplay5509 : Numerics.SpanFeatureBounds (atomOwner ⟨5509,by decide⟩) (atomSpan ⟨5509,by decide⟩) (atomLeft ⟨5509,by decide⟩) (atomRight ⟨5509,by decide⟩) := by
  have hs : atomSpan ⟨5509,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5509,by decide⟩ = (⟨676365,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5509,by decide⟩ = (⟨57068947,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5509_0_0j0
  · exact n5509_0_0j1
  · exact n5509_0_0j2
  · exact n5509_0_0j3
  · exact n5509_0_0j4
  · exact n5509_0_0j5
  · exact n5509_0_0j6
  · exact n5509_0_0j7
  · exact n5509_0_0j8
  · exact n5509_0_0j9
  · exact n5509_0_0j10
private theorem n5510_0_0j0 : SpanFeatureComponent (atomOwner ⟨5510,by decide⟩) 129 (⟨57068947,88473600,by decide,by decide⟩ : ℚ) (⟨456557293,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5510_0_0v (by simp) n5510_0_0t0
private theorem n5510_0_0j1 : SpanFeatureComponent (atomOwner ⟨5510,by decide⟩) 129 (⟨57068947,88473600,by decide,by decide⟩ : ℚ) (⟨456557293,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5510_0_0v (by simp) n5510_0_0t1
private theorem n5510_0_0j2 : SpanFeatureComponent (atomOwner ⟨5510,by decide⟩) 129 (⟨57068947,88473600,by decide,by decide⟩ : ℚ) (⟨456557293,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5510_0_0v (by simp) n5510_0_0t2
private theorem n5510_0_0j3 : SpanFeatureComponent (atomOwner ⟨5510,by decide⟩) 129 (⟨57068947,88473600,by decide,by decide⟩ : ℚ) (⟨456557293,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5510_0_0v (by simp) n5510_0_0t3
private theorem n5510_0_0j5 : SpanFeatureComponent (atomOwner ⟨5510,by decide⟩) 129 (⟨57068947,88473600,by decide,by decide⟩ : ℚ) (⟨456557293,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5510_0_0v (by simp) n5510_0_0t5
private theorem n5510_0_0j6 : SpanFeatureComponent (atomOwner ⟨5510,by decide⟩) 129 (⟨57068947,88473600,by decide,by decide⟩ : ℚ) (⟨456557293,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5510_0_0v (fun _ => activeSpan129) n5510_0_0t6
private theorem n5510_0_0j7 : SpanFeatureComponent (atomOwner ⟨5510,by decide⟩) 129 (⟨57068947,88473600,by decide,by decide⟩ : ℚ) (⟨456557293,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5510_0_0v (by simp) n5510_0_0t7
private theorem n5510_0_0j8 : SpanFeatureComponent (atomOwner ⟨5510,by decide⟩) 129 (⟨57068947,88473600,by decide,by decide⟩ : ℚ) (⟨456557293,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5510_0_0v (by simp) n5510_0_0t8
private theorem n5510_0_0j9 : SpanFeatureComponent (atomOwner ⟨5510,by decide⟩) 129 (⟨57068947,88473600,by decide,by decide⟩ : ℚ) (⟨456557293,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5510_0_0v (by simp) n5510_0_0t9
private theorem n5510_0_0j4 : SpanFeatureComponent (atomOwner ⟨5510,by decide⟩) 129 (⟨57068947,88473600,by decide,by decide⟩ : ℚ) (⟨456557293,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5510_valid endpointValue5511_valid endpointPass5510_4
private theorem n5510_0_0j10 : SpanFeatureComponent (atomOwner ⟨5510,by decide⟩) 129 (⟨57068947,88473600,by decide,by decide⟩ : ℚ) (⟨456557293,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5510_valid endpointValue5511_valid endpointPass5510_10
theorem atomReplay5510 : Numerics.SpanFeatureBounds (atomOwner ⟨5510,by decide⟩) (atomSpan ⟨5510,by decide⟩) (atomLeft ⟨5510,by decide⟩) (atomRight ⟨5510,by decide⟩) := by
  have hs : atomSpan ⟨5510,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5510,by decide⟩ = (⟨57068947,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5510,by decide⟩ = (⟨456557293,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5510_0_0j0
  · exact n5510_0_0j1
  · exact n5510_0_0j2
  · exact n5510_0_0j3
  · exact n5510_0_0j4
  · exact n5510_0_0j5
  · exact n5510_0_0j6
  · exact n5510_0_0j7
  · exact n5510_0_0j8
  · exact n5510_0_0j9
  · exact n5510_0_0j10
private theorem n5511_0_0j0 : SpanFeatureComponent (atomOwner ⟨5511,by decide⟩) 129 (⟨456557293,707788800,by decide,by decide⟩ : ℚ) (⟨52843,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5511_0_0v (by simp) n5511_0_0t0
private theorem n5511_0_0j1 : SpanFeatureComponent (atomOwner ⟨5511,by decide⟩) 129 (⟨456557293,707788800,by decide,by decide⟩ : ℚ) (⟨52843,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5511_0_0v (by simp) n5511_0_0t1
private theorem n5511_0_0j2 : SpanFeatureComponent (atomOwner ⟨5511,by decide⟩) 129 (⟨456557293,707788800,by decide,by decide⟩ : ℚ) (⟨52843,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5511_0_0v (by simp) n5511_0_0t2
private theorem n5511_0_0j3 : SpanFeatureComponent (atomOwner ⟨5511,by decide⟩) 129 (⟨456557293,707788800,by decide,by decide⟩ : ℚ) (⟨52843,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5511_0_0v (by simp) n5511_0_0t3
private theorem n5511_0_0j5 : SpanFeatureComponent (atomOwner ⟨5511,by decide⟩) 129 (⟨456557293,707788800,by decide,by decide⟩ : ℚ) (⟨52843,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5511_0_0v (by simp) n5511_0_0t5
private theorem n5511_0_0j6 : SpanFeatureComponent (atomOwner ⟨5511,by decide⟩) 129 (⟨456557293,707788800,by decide,by decide⟩ : ℚ) (⟨52843,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5511_0_0v (fun _ => activeSpan129) n5511_0_0t6
private theorem n5511_0_0j7 : SpanFeatureComponent (atomOwner ⟨5511,by decide⟩) 129 (⟨456557293,707788800,by decide,by decide⟩ : ℚ) (⟨52843,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5511_0_0v (by simp) n5511_0_0t7
private theorem n5511_0_0j8 : SpanFeatureComponent (atomOwner ⟨5511,by decide⟩) 129 (⟨456557293,707788800,by decide,by decide⟩ : ℚ) (⟨52843,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5511_0_0v (by simp) n5511_0_0t8
private theorem n5511_0_0j9 : SpanFeatureComponent (atomOwner ⟨5511,by decide⟩) 129 (⟨456557293,707788800,by decide,by decide⟩ : ℚ) (⟨52843,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5511_0_0v (by simp) n5511_0_0t9
private theorem n5511_0_0j4 : SpanFeatureComponent (atomOwner ⟨5511,by decide⟩) 129 (⟨456557293,707788800,by decide,by decide⟩ : ℚ) (⟨52843,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5511_valid endpointValue5512_valid endpointPass5511_4
private theorem n5511_0_0j10 : SpanFeatureComponent (atomOwner ⟨5511,by decide⟩) 129 (⟨456557293,707788800,by decide,by decide⟩ : ℚ) (⟨52843,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5511_valid endpointValue5512_valid endpointPass5511_10
theorem atomReplay5511 : Numerics.SpanFeatureBounds (atomOwner ⟨5511,by decide⟩) (atomSpan ⟨5511,by decide⟩) (atomLeft ⟨5511,by decide⟩) (atomRight ⟨5511,by decide⟩) := by
  have hs : atomSpan ⟨5511,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5511,by decide⟩ = (⟨456557293,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5511,by decide⟩ = (⟨52843,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5511_0_0j0
  · exact n5511_0_0j1
  · exact n5511_0_0j2
  · exact n5511_0_0j3
  · exact n5511_0_0j4
  · exact n5511_0_0j5
  · exact n5511_0_0j6
  · exact n5511_0_0j7
  · exact n5511_0_0j8
  · exact n5511_0_0j9
  · exact n5511_0_0j10
private theorem n5512_0_0j0 : SpanFeatureComponent (atomOwner ⟨5512,by decide⟩) 129 (⟨52843,81920,by decide,by decide⟩ : ℚ) (⟨456570251,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5512_0_0v (by simp) n5512_0_0t0
private theorem n5512_0_0j1 : SpanFeatureComponent (atomOwner ⟨5512,by decide⟩) 129 (⟨52843,81920,by decide,by decide⟩ : ℚ) (⟨456570251,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5512_0_0v (by simp) n5512_0_0t1
private theorem n5512_0_0j2 : SpanFeatureComponent (atomOwner ⟨5512,by decide⟩) 129 (⟨52843,81920,by decide,by decide⟩ : ℚ) (⟨456570251,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5512_0_0v (by simp) n5512_0_0t2
private theorem n5512_0_0j3 : SpanFeatureComponent (atomOwner ⟨5512,by decide⟩) 129 (⟨52843,81920,by decide,by decide⟩ : ℚ) (⟨456570251,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5512_0_0v (by simp) n5512_0_0t3
private theorem n5512_0_0j5 : SpanFeatureComponent (atomOwner ⟨5512,by decide⟩) 129 (⟨52843,81920,by decide,by decide⟩ : ℚ) (⟨456570251,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5512_0_0v (by simp) n5512_0_0t5
private theorem n5512_0_0j6 : SpanFeatureComponent (atomOwner ⟨5512,by decide⟩) 129 (⟨52843,81920,by decide,by decide⟩ : ℚ) (⟨456570251,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5512_0_0v (fun _ => activeSpan129) n5512_0_0t6
private theorem n5512_0_0j7 : SpanFeatureComponent (atomOwner ⟨5512,by decide⟩) 129 (⟨52843,81920,by decide,by decide⟩ : ℚ) (⟨456570251,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5512_0_0v (by simp) n5512_0_0t7
private theorem n5512_0_0j8 : SpanFeatureComponent (atomOwner ⟨5512,by decide⟩) 129 (⟨52843,81920,by decide,by decide⟩ : ℚ) (⟨456570251,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5512_0_0v (by simp) n5512_0_0t8
private theorem n5512_0_0j9 : SpanFeatureComponent (atomOwner ⟨5512,by decide⟩) 129 (⟨52843,81920,by decide,by decide⟩ : ℚ) (⟨456570251,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5512_0_0v (by simp) n5512_0_0t9
private theorem n5512_0_0j4 : SpanFeatureComponent (atomOwner ⟨5512,by decide⟩) 129 (⟨52843,81920,by decide,by decide⟩ : ℚ) (⟨456570251,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5512_valid endpointValue5513_valid endpointPass5512_4
private theorem n5512_0_0j10 : SpanFeatureComponent (atomOwner ⟨5512,by decide⟩) 129 (⟨52843,81920,by decide,by decide⟩ : ℚ) (⟨456570251,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5512_valid endpointValue5513_valid endpointPass5512_10
theorem atomReplay5512 : Numerics.SpanFeatureBounds (atomOwner ⟨5512,by decide⟩) (atomSpan ⟨5512,by decide⟩) (atomLeft ⟨5512,by decide⟩) (atomRight ⟨5512,by decide⟩) := by
  have hs : atomSpan ⟨5512,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5512,by decide⟩ = (⟨52843,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5512,by decide⟩ = (⟨456570251,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5512_0_0j0
  · exact n5512_0_0j1
  · exact n5512_0_0j2
  · exact n5512_0_0j3
  · exact n5512_0_0j4
  · exact n5512_0_0j5
  · exact n5512_0_0j6
  · exact n5512_0_0j7
  · exact n5512_0_0j8
  · exact n5512_0_0j9
  · exact n5512_0_0j10
private theorem n5513_0_0j0 : SpanFeatureComponent (atomOwner ⟨5513,by decide⟩) 129 (⟨456570251,707788800,by decide,by decide⟩ : ℚ) (⟨135281127,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5513_0_0v (by simp) n5513_0_0t0
private theorem n5513_0_0j1 : SpanFeatureComponent (atomOwner ⟨5513,by decide⟩) 129 (⟨456570251,707788800,by decide,by decide⟩ : ℚ) (⟨135281127,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5513_0_0v (by simp) n5513_0_0t1
private theorem n5513_0_0j2 : SpanFeatureComponent (atomOwner ⟨5513,by decide⟩) 129 (⟨456570251,707788800,by decide,by decide⟩ : ℚ) (⟨135281127,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5513_0_0v (by simp) n5513_0_0t2
private theorem n5513_0_0j3 : SpanFeatureComponent (atomOwner ⟨5513,by decide⟩) 129 (⟨456570251,707788800,by decide,by decide⟩ : ℚ) (⟨135281127,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5513_0_0v (by simp) n5513_0_0t3
private theorem n5513_0_0j5 : SpanFeatureComponent (atomOwner ⟨5513,by decide⟩) 129 (⟨456570251,707788800,by decide,by decide⟩ : ℚ) (⟨135281127,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5513_0_0v (by simp) n5513_0_0t5
private theorem n5513_0_0j6 : SpanFeatureComponent (atomOwner ⟨5513,by decide⟩) 129 (⟨456570251,707788800,by decide,by decide⟩ : ℚ) (⟨135281127,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5513_0_0v (fun _ => activeSpan129) n5513_0_0t6
private theorem n5513_0_0j7 : SpanFeatureComponent (atomOwner ⟨5513,by decide⟩) 129 (⟨456570251,707788800,by decide,by decide⟩ : ℚ) (⟨135281127,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5513_0_0v (by simp) n5513_0_0t7
private theorem n5513_0_0j8 : SpanFeatureComponent (atomOwner ⟨5513,by decide⟩) 129 (⟨456570251,707788800,by decide,by decide⟩ : ℚ) (⟨135281127,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5513_0_0v (by simp) n5513_0_0t8
private theorem n5513_0_0j9 : SpanFeatureComponent (atomOwner ⟨5513,by decide⟩) 129 (⟨456570251,707788800,by decide,by decide⟩ : ℚ) (⟨135281127,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5513_0_0v (by simp) n5513_0_0t9
private theorem n5513_0_0j4 : SpanFeatureComponent (atomOwner ⟨5513,by decide⟩) 129 (⟨456570251,707788800,by decide,by decide⟩ : ℚ) (⟨135281127,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5513_valid endpointValue5514_valid endpointPass5513_4
private theorem n5513_0_0j10 : SpanFeatureComponent (atomOwner ⟨5513,by decide⟩) 129 (⟨456570251,707788800,by decide,by decide⟩ : ℚ) (⟨135281127,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5513_valid endpointValue5514_valid endpointPass5513_10
theorem atomReplay5513 : Numerics.SpanFeatureBounds (atomOwner ⟨5513,by decide⟩) (atomSpan ⟨5513,by decide⟩) (atomLeft ⟨5513,by decide⟩) (atomRight ⟨5513,by decide⟩) := by
  have hs : atomSpan ⟨5513,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5513,by decide⟩ = (⟨456570251,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5513,by decide⟩ = (⟨135281127,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5513_0_0j0
  · exact n5513_0_0j1
  · exact n5513_0_0j2
  · exact n5513_0_0j3
  · exact n5513_0_0j4
  · exact n5513_0_0j5
  · exact n5513_0_0j6
  · exact n5513_0_0j7
  · exact n5513_0_0j8
  · exact n5513_0_0j9
  · exact n5513_0_0j10
private theorem n5514_0_0j0 : SpanFeatureComponent (atomOwner ⟨5514,by decide⟩) 129 (⟨135281127,209715200,by decide,by decide⟩ : ℚ) (⟨11414437,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5514_0_0v (by simp) n5514_0_0t0
private theorem n5514_0_0j1 : SpanFeatureComponent (atomOwner ⟨5514,by decide⟩) 129 (⟨135281127,209715200,by decide,by decide⟩ : ℚ) (⟨11414437,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5514_0_0v (by simp) n5514_0_0t1
private theorem n5514_0_0j2 : SpanFeatureComponent (atomOwner ⟨5514,by decide⟩) 129 (⟨135281127,209715200,by decide,by decide⟩ : ℚ) (⟨11414437,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5514_0_0v (by simp) n5514_0_0t2
private theorem n5514_0_0j3 : SpanFeatureComponent (atomOwner ⟨5514,by decide⟩) 129 (⟨135281127,209715200,by decide,by decide⟩ : ℚ) (⟨11414437,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5514_0_0v (by simp) n5514_0_0t3
private theorem n5514_0_0j5 : SpanFeatureComponent (atomOwner ⟨5514,by decide⟩) 129 (⟨135281127,209715200,by decide,by decide⟩ : ℚ) (⟨11414437,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5514_0_0v (by simp) n5514_0_0t5
private theorem n5514_0_0j6 : SpanFeatureComponent (atomOwner ⟨5514,by decide⟩) 129 (⟨135281127,209715200,by decide,by decide⟩ : ℚ) (⟨11414437,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5514_0_0v (fun _ => activeSpan129) n5514_0_0t6
private theorem n5514_0_0j7 : SpanFeatureComponent (atomOwner ⟨5514,by decide⟩) 129 (⟨135281127,209715200,by decide,by decide⟩ : ℚ) (⟨11414437,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5514_0_0v (by simp) n5514_0_0t7
private theorem n5514_0_0j8 : SpanFeatureComponent (atomOwner ⟨5514,by decide⟩) 129 (⟨135281127,209715200,by decide,by decide⟩ : ℚ) (⟨11414437,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5514_0_0v (by simp) n5514_0_0t8
private theorem n5514_0_0j9 : SpanFeatureComponent (atomOwner ⟨5514,by decide⟩) 129 (⟨135281127,209715200,by decide,by decide⟩ : ℚ) (⟨11414437,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5514_0_0v (by simp) n5514_0_0t9
private theorem n5514_0_0j4 : SpanFeatureComponent (atomOwner ⟨5514,by decide⟩) 129 (⟨135281127,209715200,by decide,by decide⟩ : ℚ) (⟨11414437,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5514_valid endpointValue5515_valid endpointPass5514_4
private theorem n5514_0_0j10 : SpanFeatureComponent (atomOwner ⟨5514,by decide⟩) 129 (⟨135281127,209715200,by decide,by decide⟩ : ℚ) (⟨11414437,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5514_valid endpointValue5515_valid endpointPass5514_10
theorem atomReplay5514 : Numerics.SpanFeatureBounds (atomOwner ⟨5514,by decide⟩) (atomSpan ⟨5514,by decide⟩) (atomLeft ⟨5514,by decide⟩) (atomRight ⟨5514,by decide⟩) := by
  have hs : atomSpan ⟨5514,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5514,by decide⟩ = (⟨135281127,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5514,by decide⟩ = (⟨11414437,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5514_0_0j0
  · exact n5514_0_0j1
  · exact n5514_0_0j2
  · exact n5514_0_0j3
  · exact n5514_0_0j4
  · exact n5514_0_0j5
  · exact n5514_0_0j6
  · exact n5514_0_0j7
  · exact n5514_0_0j8
  · exact n5514_0_0j9
  · exact n5514_0_0j10
private theorem n5515_0_0j0 : SpanFeatureComponent (atomOwner ⟨5515,by decide⟩) 129 (⟨11414437,17694720,by decide,by decide⟩ : ℚ) (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5515_0_0v (by simp) n5515_0_0t0
private theorem n5515_0_0j1 : SpanFeatureComponent (atomOwner ⟨5515,by decide⟩) 129 (⟨11414437,17694720,by decide,by decide⟩ : ℚ) (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5515_0_0v (by simp) n5515_0_0t1
private theorem n5515_0_0j2 : SpanFeatureComponent (atomOwner ⟨5515,by decide⟩) 129 (⟨11414437,17694720,by decide,by decide⟩ : ℚ) (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5515_0_0v (by simp) n5515_0_0t2
private theorem n5515_0_0j3 : SpanFeatureComponent (atomOwner ⟨5515,by decide⟩) 129 (⟨11414437,17694720,by decide,by decide⟩ : ℚ) (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5515_0_0v (by simp) n5515_0_0t3
private theorem n5515_0_0j5 : SpanFeatureComponent (atomOwner ⟨5515,by decide⟩) 129 (⟨11414437,17694720,by decide,by decide⟩ : ℚ) (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5515_0_0v (by simp) n5515_0_0t5
private theorem n5515_0_0j6 : SpanFeatureComponent (atomOwner ⟨5515,by decide⟩) 129 (⟨11414437,17694720,by decide,by decide⟩ : ℚ) (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5515_0_0v (fun _ => activeSpan129) n5515_0_0t6
private theorem n5515_0_0j7 : SpanFeatureComponent (atomOwner ⟨5515,by decide⟩) 129 (⟨11414437,17694720,by decide,by decide⟩ : ℚ) (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5515_0_0v (by simp) n5515_0_0t7
private theorem n5515_0_0j8 : SpanFeatureComponent (atomOwner ⟨5515,by decide⟩) 129 (⟨11414437,17694720,by decide,by decide⟩ : ℚ) (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5515_0_0v (by simp) n5515_0_0t8
private theorem n5515_0_0j9 : SpanFeatureComponent (atomOwner ⟨5515,by decide⟩) 129 (⟨11414437,17694720,by decide,by decide⟩ : ℚ) (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5515_0_0v (by simp) n5515_0_0t9
private theorem n5515_0_0j4 : SpanFeatureComponent (atomOwner ⟨5515,by decide⟩) 129 (⟨11414437,17694720,by decide,by decide⟩ : ℚ) (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5515_valid endpointValue5516_valid endpointPass5515_4
private theorem n5515_0_0j10 : SpanFeatureComponent (atomOwner ⟨5515,by decide⟩) 129 (⟨11414437,17694720,by decide,by decide⟩ : ℚ) (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5515_valid endpointValue5516_valid endpointPass5515_10
theorem atomReplay5515 : Numerics.SpanFeatureBounds (atomOwner ⟨5515,by decide⟩) (atomSpan ⟨5515,by decide⟩) (atomLeft ⟨5515,by decide⟩) (atomRight ⟨5515,by decide⟩) := by
  have hs : atomSpan ⟨5515,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5515,by decide⟩ = (⟨11414437,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5515,by decide⟩ = (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5515_0_0j0
  · exact n5515_0_0j1
  · exact n5515_0_0j2
  · exact n5515_0_0j3
  · exact n5515_0_0j4
  · exact n5515_0_0j5
  · exact n5515_0_0j6
  · exact n5515_0_0j7
  · exact n5515_0_0j8
  · exact n5515_0_0j9
  · exact n5515_0_0j10
private theorem n5516_0_0j0 : SpanFeatureComponent (atomOwner ⟨5516,by decide⟩) 129 (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) (⟨16910563,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5516_0_0v (by simp) n5516_0_0t0
private theorem n5516_0_0j1 : SpanFeatureComponent (atomOwner ⟨5516,by decide⟩) 129 (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) (⟨16910563,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5516_0_0v (by simp) n5516_0_0t1
private theorem n5516_0_0j2 : SpanFeatureComponent (atomOwner ⟨5516,by decide⟩) 129 (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) (⟨16910563,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5516_0_0v (by simp) n5516_0_0t2
private theorem n5516_0_0j3 : SpanFeatureComponent (atomOwner ⟨5516,by decide⟩) 129 (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) (⟨16910563,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5516_0_0v (by simp) n5516_0_0t3
private theorem n5516_0_0j5 : SpanFeatureComponent (atomOwner ⟨5516,by decide⟩) 129 (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) (⟨16910563,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5516_0_0v (by simp) n5516_0_0t5
private theorem n5516_0_0j6 : SpanFeatureComponent (atomOwner ⟨5516,by decide⟩) 129 (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) (⟨16910563,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5516_0_0v (fun _ => activeSpan129) n5516_0_0t6
private theorem n5516_0_0j7 : SpanFeatureComponent (atomOwner ⟨5516,by decide⟩) 129 (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) (⟨16910563,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5516_0_0v (by simp) n5516_0_0t7
private theorem n5516_0_0j8 : SpanFeatureComponent (atomOwner ⟨5516,by decide⟩) 129 (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) (⟨16910563,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5516_0_0v (by simp) n5516_0_0t8
private theorem n5516_0_0j9 : SpanFeatureComponent (atomOwner ⟨5516,by decide⟩) 129 (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) (⟨16910563,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5516_0_0v (by simp) n5516_0_0t9
private theorem n5516_0_0j4 : SpanFeatureComponent (atomOwner ⟨5516,by decide⟩) 129 (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) (⟨16910563,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5516_valid endpointValue5517_valid endpointPass5516_4
private theorem n5516_0_0j10 : SpanFeatureComponent (atomOwner ⟨5516,by decide⟩) 129 (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) (⟨16910563,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5516_valid endpointValue5517_valid endpointPass5516_10
theorem atomReplay5516 : Numerics.SpanFeatureBounds (atomOwner ⟨5516,by decide⟩) (atomSpan ⟨5516,by decide⟩) (atomLeft ⟨5516,by decide⟩) (atomRight ⟨5516,by decide⟩) := by
  have hs : atomSpan ⟨5516,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5516,by decide⟩ = (⟨730530047,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5516,by decide⟩ = (⟨16910563,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5516_0_0j0
  · exact n5516_0_0j1
  · exact n5516_0_0j2
  · exact n5516_0_0j3
  · exact n5516_0_0j4
  · exact n5516_0_0j5
  · exact n5516_0_0j6
  · exact n5516_0_0j7
  · exact n5516_0_0j8
  · exact n5516_0_0j9
  · exact n5516_0_0j10
private theorem n5517_0_0j0 : SpanFeatureComponent (atomOwner ⟨5517,by decide⟩) 129 (⟨16910563,26214400,by decide,by decide⟩ : ℚ) (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5517_0_0v (by simp) n5517_0_0t0
private theorem n5517_0_0j1 : SpanFeatureComponent (atomOwner ⟨5517,by decide⟩) 129 (⟨16910563,26214400,by decide,by decide⟩ : ℚ) (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5517_0_0v (by simp) n5517_0_0t1
private theorem n5517_0_0j2 : SpanFeatureComponent (atomOwner ⟨5517,by decide⟩) 129 (⟨16910563,26214400,by decide,by decide⟩ : ℚ) (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5517_0_0v (by simp) n5517_0_0t2
private theorem n5517_0_0j3 : SpanFeatureComponent (atomOwner ⟨5517,by decide⟩) 129 (⟨16910563,26214400,by decide,by decide⟩ : ℚ) (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5517_0_0v (by simp) n5517_0_0t3
private theorem n5517_0_0j5 : SpanFeatureComponent (atomOwner ⟨5517,by decide⟩) 129 (⟨16910563,26214400,by decide,by decide⟩ : ℚ) (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5517_0_0v (by simp) n5517_0_0t5
private theorem n5517_0_0j6 : SpanFeatureComponent (atomOwner ⟨5517,by decide⟩) 129 (⟨16910563,26214400,by decide,by decide⟩ : ℚ) (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5517_0_0v (fun _ => activeSpan129) n5517_0_0t6
private theorem n5517_0_0j7 : SpanFeatureComponent (atomOwner ⟨5517,by decide⟩) 129 (⟨16910563,26214400,by decide,by decide⟩ : ℚ) (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5517_0_0v (by simp) n5517_0_0t7
private theorem n5517_0_0j8 : SpanFeatureComponent (atomOwner ⟨5517,by decide⟩) 129 (⟨16910563,26214400,by decide,by decide⟩ : ℚ) (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5517_0_0v (by simp) n5517_0_0t8
private theorem n5517_0_0j9 : SpanFeatureComponent (atomOwner ⟨5517,by decide⟩) 129 (⟨16910563,26214400,by decide,by decide⟩ : ℚ) (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5517_0_0v (by simp) n5517_0_0t9
private theorem n5517_0_0j4 : SpanFeatureComponent (atomOwner ⟨5517,by decide⟩) 129 (⟨16910563,26214400,by decide,by decide⟩ : ℚ) (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5517_valid endpointValue5518_valid endpointPass5517_4
private theorem n5517_0_0j10 : SpanFeatureComponent (atomOwner ⟨5517,by decide⟩) 129 (⟨16910563,26214400,by decide,by decide⟩ : ℚ) (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5517_valid endpointValue5518_valid endpointPass5517_10
theorem atomReplay5517 : Numerics.SpanFeatureBounds (atomOwner ⟨5517,by decide⟩) (atomSpan ⟨5517,by decide⟩) (atomLeft ⟨5517,by decide⟩) (atomRight ⟨5517,by decide⟩) := by
  have hs : atomSpan ⟨5517,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5517,by decide⟩ = (⟨16910563,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5517,by decide⟩ = (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5517_0_0j0
  · exact n5517_0_0j1
  · exact n5517_0_0j2
  · exact n5517_0_0j3
  · exact n5517_0_0j4
  · exact n5517_0_0j5
  · exact n5517_0_0j6
  · exact n5517_0_0j7
  · exact n5517_0_0j8
  · exact n5517_0_0j9
  · exact n5517_0_0j10
private theorem n5518_0_0j0 : SpanFeatureComponent (atomOwner ⟨5518,by decide⟩) 129 (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) (⟨111473,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5518_0_0v (by simp) n5518_0_0t0
private theorem n5518_0_0j1 : SpanFeatureComponent (atomOwner ⟨5518,by decide⟩) 129 (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) (⟨111473,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5518_0_0v (by simp) n5518_0_0t1
private theorem n5518_0_0j2 : SpanFeatureComponent (atomOwner ⟨5518,by decide⟩) 129 (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) (⟨111473,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5518_0_0v (by simp) n5518_0_0t2
private theorem n5518_0_0j3 : SpanFeatureComponent (atomOwner ⟨5518,by decide⟩) 129 (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) (⟨111473,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5518_0_0v (by simp) n5518_0_0t3
private theorem n5518_0_0j5 : SpanFeatureComponent (atomOwner ⟨5518,by decide⟩) 129 (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) (⟨111473,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5518_0_0v (by simp) n5518_0_0t5
private theorem n5518_0_0j6 : SpanFeatureComponent (atomOwner ⟨5518,by decide⟩) 129 (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) (⟨111473,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5518_0_0v (fun _ => activeSpan129) n5518_0_0t6
private theorem n5518_0_0j7 : SpanFeatureComponent (atomOwner ⟨5518,by decide⟩) 129 (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) (⟨111473,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5518_0_0v (by simp) n5518_0_0t7
private theorem n5518_0_0j8 : SpanFeatureComponent (atomOwner ⟨5518,by decide⟩) 129 (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) (⟨111473,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5518_0_0v (by simp) n5518_0_0t8
private theorem n5518_0_0j9 : SpanFeatureComponent (atomOwner ⟨5518,by decide⟩) 129 (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) (⟨111473,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5518_0_0v (by simp) n5518_0_0t9
private theorem n5518_0_0j4 : SpanFeatureComponent (atomOwner ⟨5518,by decide⟩) 129 (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) (⟨111473,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5518_valid endpointValue5519_valid endpointPass5518_4
private theorem n5518_0_0j10 : SpanFeatureComponent (atomOwner ⟨5518,by decide⟩) 129 (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) (⟨111473,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5518_valid endpointValue5519_valid endpointPass5518_10
theorem atomReplay5518 : Numerics.SpanFeatureBounds (atomOwner ⟨5518,by decide⟩) (atomSpan ⟨5518,by decide⟩) (atomLeft ⟨5518,by decide⟩) (atomRight ⟨5518,by decide⟩) := by
  have hs : atomSpan ⟨5518,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5518,by decide⟩ = (⟨3652713953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5518,by decide⟩ = (⟨111473,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5518_0_0j0
  · exact n5518_0_0j1
  · exact n5518_0_0j2
  · exact n5518_0_0j3
  · exact n5518_0_0j4
  · exact n5518_0_0j5
  · exact n5518_0_0j6
  · exact n5518_0_0j7
  · exact n5518_0_0j8
  · exact n5518_0_0j9
  · exact n5518_0_0j10
private theorem n5519_0_0j0 : SpanFeatureComponent (atomOwner ⟨5519,by decide⟩) 129 (⟨111473,172800,by decide,by decide⟩ : ℚ) (⟨27057641,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5519_0_0v (by simp) n5519_0_0t0
private theorem n5519_0_0j1 : SpanFeatureComponent (atomOwner ⟨5519,by decide⟩) 129 (⟨111473,172800,by decide,by decide⟩ : ℚ) (⟨27057641,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5519_0_0v (by simp) n5519_0_0t1
private theorem n5519_0_0j2 : SpanFeatureComponent (atomOwner ⟨5519,by decide⟩) 129 (⟨111473,172800,by decide,by decide⟩ : ℚ) (⟨27057641,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5519_0_0v (by simp) n5519_0_0t2
private theorem n5519_0_0j3 : SpanFeatureComponent (atomOwner ⟨5519,by decide⟩) 129 (⟨111473,172800,by decide,by decide⟩ : ℚ) (⟨27057641,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5519_0_0v (by simp) n5519_0_0t3
private theorem n5519_0_0j5 : SpanFeatureComponent (atomOwner ⟨5519,by decide⟩) 129 (⟨111473,172800,by decide,by decide⟩ : ℚ) (⟨27057641,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5519_0_0v (by simp) n5519_0_0t5
private theorem n5519_0_0j6 : SpanFeatureComponent (atomOwner ⟨5519,by decide⟩) 129 (⟨111473,172800,by decide,by decide⟩ : ℚ) (⟨27057641,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5519_0_0v (fun _ => activeSpan129) n5519_0_0t6
private theorem n5519_0_0j7 : SpanFeatureComponent (atomOwner ⟨5519,by decide⟩) 129 (⟨111473,172800,by decide,by decide⟩ : ℚ) (⟨27057641,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5519_0_0v (by simp) n5519_0_0t7
private theorem n5519_0_0j8 : SpanFeatureComponent (atomOwner ⟨5519,by decide⟩) 129 (⟨111473,172800,by decide,by decide⟩ : ℚ) (⟨27057641,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5519_0_0v (by simp) n5519_0_0t8
private theorem n5519_0_0j9 : SpanFeatureComponent (atomOwner ⟨5519,by decide⟩) 129 (⟨111473,172800,by decide,by decide⟩ : ℚ) (⟨27057641,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5519_0_0v (by simp) n5519_0_0t9
private theorem n5519_0_0j4 : SpanFeatureComponent (atomOwner ⟨5519,by decide⟩) 129 (⟨111473,172800,by decide,by decide⟩ : ℚ) (⟨27057641,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5519_valid endpointValue5520_valid endpointPass5519_4
private theorem n5519_0_0j10 : SpanFeatureComponent (atomOwner ⟨5519,by decide⟩) 129 (⟨111473,172800,by decide,by decide⟩ : ℚ) (⟨27057641,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5519_valid endpointValue5520_valid endpointPass5519_10
theorem atomReplay5519 : Numerics.SpanFeatureBounds (atomOwner ⟨5519,by decide⟩) (atomSpan ⟨5519,by decide⟩) (atomLeft ⟨5519,by decide⟩) (atomRight ⟨5519,by decide⟩) := by
  have hs : atomSpan ⟨5519,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5519,by decide⟩ = (⟨111473,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5519,by decide⟩ = (⟨27057641,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5519_0_0j0
  · exact n5519_0_0j1
  · exact n5519_0_0j2
  · exact n5519_0_0j3
  · exact n5519_0_0j4
  · exact n5519_0_0j5
  · exact n5519_0_0j6
  · exact n5519_0_0j7
  · exact n5519_0_0j8
  · exact n5519_0_0j9
  · exact n5519_0_0j10
private theorem n5520_0_0j0 : SpanFeatureComponent (atomOwner ⟨5520,by decide⟩) 129 (⟨27057641,41943040,by decide,by decide⟩ : ℚ) (⟨91320419,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5520_0_0v (by simp) n5520_0_0t0
private theorem n5520_0_0j1 : SpanFeatureComponent (atomOwner ⟨5520,by decide⟩) 129 (⟨27057641,41943040,by decide,by decide⟩ : ℚ) (⟨91320419,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5520_0_0v (by simp) n5520_0_0t1
private theorem n5520_0_0j2 : SpanFeatureComponent (atomOwner ⟨5520,by decide⟩) 129 (⟨27057641,41943040,by decide,by decide⟩ : ℚ) (⟨91320419,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5520_0_0v (by simp) n5520_0_0t2
private theorem n5520_0_0j3 : SpanFeatureComponent (atomOwner ⟨5520,by decide⟩) 129 (⟨27057641,41943040,by decide,by decide⟩ : ℚ) (⟨91320419,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5520_0_0v (by simp) n5520_0_0t3
private theorem n5520_0_0j5 : SpanFeatureComponent (atomOwner ⟨5520,by decide⟩) 129 (⟨27057641,41943040,by decide,by decide⟩ : ℚ) (⟨91320419,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5520_0_0v (by simp) n5520_0_0t5
private theorem n5520_0_0j6 : SpanFeatureComponent (atomOwner ⟨5520,by decide⟩) 129 (⟨27057641,41943040,by decide,by decide⟩ : ℚ) (⟨91320419,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5520_0_0v (fun _ => activeSpan129) n5520_0_0t6
private theorem n5520_0_0j7 : SpanFeatureComponent (atomOwner ⟨5520,by decide⟩) 129 (⟨27057641,41943040,by decide,by decide⟩ : ℚ) (⟨91320419,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5520_0_0v (by simp) n5520_0_0t7
private theorem n5520_0_0j8 : SpanFeatureComponent (atomOwner ⟨5520,by decide⟩) 129 (⟨27057641,41943040,by decide,by decide⟩ : ℚ) (⟨91320419,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5520_0_0v (by simp) n5520_0_0t8
private theorem n5520_0_0j9 : SpanFeatureComponent (atomOwner ⟨5520,by decide⟩) 129 (⟨27057641,41943040,by decide,by decide⟩ : ℚ) (⟨91320419,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5520_0_0v (by simp) n5520_0_0t9
private theorem n5520_0_0j4 : SpanFeatureComponent (atomOwner ⟨5520,by decide⟩) 129 (⟨27057641,41943040,by decide,by decide⟩ : ℚ) (⟨91320419,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5520_valid endpointValue5521_valid endpointPass5520_4
private theorem n5520_0_0j10 : SpanFeatureComponent (atomOwner ⟨5520,by decide⟩) 129 (⟨27057641,41943040,by decide,by decide⟩ : ℚ) (⟨91320419,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5520_valid endpointValue5521_valid endpointPass5520_10
theorem atomReplay5520 : Numerics.SpanFeatureBounds (atomOwner ⟨5520,by decide⟩) (atomSpan ⟨5520,by decide⟩) (atomLeft ⟨5520,by decide⟩) (atomRight ⟨5520,by decide⟩) := by
  have hs : atomSpan ⟨5520,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5520,by decide⟩ = (⟨27057641,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5520,by decide⟩ = (⟨91320419,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5520_0_0j0
  · exact n5520_0_0j1
  · exact n5520_0_0j2
  · exact n5520_0_0j3
  · exact n5520_0_0j4
  · exact n5520_0_0j5
  · exact n5520_0_0j6
  · exact n5520_0_0j7
  · exact n5520_0_0j8
  · exact n5520_0_0j9
  · exact n5520_0_0j10
private theorem n5521_0_0j0 : SpanFeatureComponent (atomOwner ⟨5521,by decide⟩) 129 (⟨91320419,141557760,by decide,by decide⟩ : ℚ) (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5521_0_0v (by simp) n5521_0_0t0
private theorem n5521_0_0j1 : SpanFeatureComponent (atomOwner ⟨5521,by decide⟩) 129 (⟨91320419,141557760,by decide,by decide⟩ : ℚ) (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5521_0_0v (by simp) n5521_0_0t1
private theorem n5521_0_0j2 : SpanFeatureComponent (atomOwner ⟨5521,by decide⟩) 129 (⟨91320419,141557760,by decide,by decide⟩ : ℚ) (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5521_0_0v (by simp) n5521_0_0t2
private theorem n5521_0_0j3 : SpanFeatureComponent (atomOwner ⟨5521,by decide⟩) 129 (⟨91320419,141557760,by decide,by decide⟩ : ℚ) (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5521_0_0v (by simp) n5521_0_0t3
private theorem n5521_0_0j5 : SpanFeatureComponent (atomOwner ⟨5521,by decide⟩) 129 (⟨91320419,141557760,by decide,by decide⟩ : ℚ) (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5521_0_0v (by simp) n5521_0_0t5
private theorem n5521_0_0j6 : SpanFeatureComponent (atomOwner ⟨5521,by decide⟩) 129 (⟨91320419,141557760,by decide,by decide⟩ : ℚ) (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5521_0_0v (fun _ => activeSpan129) n5521_0_0t6
private theorem n5521_0_0j7 : SpanFeatureComponent (atomOwner ⟨5521,by decide⟩) 129 (⟨91320419,141557760,by decide,by decide⟩ : ℚ) (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5521_0_0v (by simp) n5521_0_0t7
private theorem n5521_0_0j8 : SpanFeatureComponent (atomOwner ⟨5521,by decide⟩) 129 (⟨91320419,141557760,by decide,by decide⟩ : ℚ) (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5521_0_0v (by simp) n5521_0_0t8
private theorem n5521_0_0j9 : SpanFeatureComponent (atomOwner ⟨5521,by decide⟩) 129 (⟨91320419,141557760,by decide,by decide⟩ : ℚ) (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5521_0_0v (by simp) n5521_0_0t9
private theorem n5521_0_0j4 : SpanFeatureComponent (atomOwner ⟨5521,by decide⟩) 129 (⟨91320419,141557760,by decide,by decide⟩ : ℚ) (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5521_valid endpointValue5522_valid endpointPass5521_4
private theorem n5521_0_0j10 : SpanFeatureComponent (atomOwner ⟨5521,by decide⟩) 129 (⟨91320419,141557760,by decide,by decide⟩ : ℚ) (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5521_valid endpointValue5522_valid endpointPass5521_10
theorem atomReplay5521 : Numerics.SpanFeatureBounds (atomOwner ⟨5521,by decide⟩) (atomSpan ⟨5521,by decide⟩) (atomLeft ⟨5521,by decide⟩) (atomRight ⟨5521,by decide⟩) := by
  have hs : atomSpan ⟨5521,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5521,by decide⟩ = (⟨91320419,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5521,by decide⟩ = (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5521_0_0j0
  · exact n5521_0_0j1
  · exact n5521_0_0j2
  · exact n5521_0_0j3
  · exact n5521_0_0j4
  · exact n5521_0_0j5
  · exact n5521_0_0j6
  · exact n5521_0_0j7
  · exact n5521_0_0j8
  · exact n5521_0_0j9
  · exact n5521_0_0j10
private theorem n5522_0_0j0 : SpanFeatureComponent (atomOwner ⟨5522,by decide⟩) 129 (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) (⟨2113941,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5522_0_0v (by simp) n5522_0_0t0
private theorem n5522_0_0j1 : SpanFeatureComponent (atomOwner ⟨5522,by decide⟩) 129 (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) (⟨2113941,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5522_0_0v (by simp) n5522_0_0t1
private theorem n5522_0_0j2 : SpanFeatureComponent (atomOwner ⟨5522,by decide⟩) 129 (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) (⟨2113941,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5522_0_0v (by simp) n5522_0_0t2
private theorem n5522_0_0j3 : SpanFeatureComponent (atomOwner ⟨5522,by decide⟩) 129 (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) (⟨2113941,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5522_0_0v (by simp) n5522_0_0t3
private theorem n5522_0_0j5 : SpanFeatureComponent (atomOwner ⟨5522,by decide⟩) 129 (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) (⟨2113941,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5522_0_0v (by simp) n5522_0_0t5
private theorem n5522_0_0j6 : SpanFeatureComponent (atomOwner ⟨5522,by decide⟩) 129 (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) (⟨2113941,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5522_0_0v (fun _ => activeSpan129) n5522_0_0t6
private theorem n5522_0_0j7 : SpanFeatureComponent (atomOwner ⟨5522,by decide⟩) 129 (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) (⟨2113941,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5522_0_0v (by simp) n5522_0_0t7
private theorem n5522_0_0j8 : SpanFeatureComponent (atomOwner ⟨5522,by decide⟩) 129 (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) (⟨2113941,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5522_0_0v (by simp) n5522_0_0t8
private theorem n5522_0_0j9 : SpanFeatureComponent (atomOwner ⟨5522,by decide⟩) 129 (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) (⟨2113941,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5522_0_0v (by simp) n5522_0_0t9
private theorem n5522_0_0j4 : SpanFeatureComponent (atomOwner ⟨5522,by decide⟩) 129 (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) (⟨2113941,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5522_valid endpointValue5523_valid endpointPass5522_4
private theorem n5522_0_0j10 : SpanFeatureComponent (atomOwner ⟨5522,by decide⟩) 129 (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) (⟨2113941,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5522_valid endpointValue5523_valid endpointPass5522_10
theorem atomReplay5522 : Numerics.SpanFeatureBounds (atomOwner ⟨5522,by decide⟩) (atomSpan ⟨5522,by decide⟩) (atomLeft ⟨5522,by decide⟩) (atomRight ⟨5522,by decide⟩) := by
  have hs : atomSpan ⟨5522,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5522,by decide⟩ = (⟨3652852933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5522,by decide⟩ = (⟨2113941,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5522_0_0j0
  · exact n5522_0_0j1
  · exact n5522_0_0j2
  · exact n5522_0_0j3
  · exact n5522_0_0j4
  · exact n5522_0_0j5
  · exact n5522_0_0j6
  · exact n5522_0_0j7
  · exact n5522_0_0j8
  · exact n5522_0_0j9
  · exact n5522_0_0j10
private theorem n5523_0_0j0 : SpanFeatureComponent (atomOwner ⟨5523,by decide⟩) 129 (⟨2113941,3276800,by decide,by decide⟩ : ℚ) (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5523_0_0v (by simp) n5523_0_0t0
private theorem n5523_0_0j1 : SpanFeatureComponent (atomOwner ⟨5523,by decide⟩) 129 (⟨2113941,3276800,by decide,by decide⟩ : ℚ) (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5523_0_0v (by simp) n5523_0_0t1
private theorem n5523_0_0j2 : SpanFeatureComponent (atomOwner ⟨5523,by decide⟩) 129 (⟨2113941,3276800,by decide,by decide⟩ : ℚ) (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5523_0_0v (by simp) n5523_0_0t2
private theorem n5523_0_0j3 : SpanFeatureComponent (atomOwner ⟨5523,by decide⟩) 129 (⟨2113941,3276800,by decide,by decide⟩ : ℚ) (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5523_0_0v (by simp) n5523_0_0t3
private theorem n5523_0_0j5 : SpanFeatureComponent (atomOwner ⟨5523,by decide⟩) 129 (⟨2113941,3276800,by decide,by decide⟩ : ℚ) (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5523_0_0v (by simp) n5523_0_0t5
private theorem n5523_0_0j6 : SpanFeatureComponent (atomOwner ⟨5523,by decide⟩) 129 (⟨2113941,3276800,by decide,by decide⟩ : ℚ) (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5523_0_0v (fun _ => activeSpan129) n5523_0_0t6
private theorem n5523_0_0j7 : SpanFeatureComponent (atomOwner ⟨5523,by decide⟩) 129 (⟨2113941,3276800,by decide,by decide⟩ : ℚ) (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5523_0_0v (by simp) n5523_0_0t7
private theorem n5523_0_0j8 : SpanFeatureComponent (atomOwner ⟨5523,by decide⟩) 129 (⟨2113941,3276800,by decide,by decide⟩ : ℚ) (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5523_0_0v (by simp) n5523_0_0t8
private theorem n5523_0_0j9 : SpanFeatureComponent (atomOwner ⟨5523,by decide⟩) 129 (⟨2113941,3276800,by decide,by decide⟩ : ℚ) (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5523_0_0v (by simp) n5523_0_0t9
private theorem n5523_0_0j4 : SpanFeatureComponent (atomOwner ⟨5523,by decide⟩) 129 (⟨2113941,3276800,by decide,by decide⟩ : ℚ) (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5523_valid endpointValue5524_valid endpointPass5523_4
private theorem n5523_0_0j10 : SpanFeatureComponent (atomOwner ⟨5523,by decide⟩) 129 (⟨2113941,3276800,by decide,by decide⟩ : ℚ) (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5523_valid endpointValue5524_valid endpointPass5523_10
theorem atomReplay5523 : Numerics.SpanFeatureBounds (atomOwner ⟨5523,by decide⟩) (atomSpan ⟨5523,by decide⟩) (atomLeft ⟨5523,by decide⟩) (atomRight ⟨5523,by decide⟩) := by
  have hs : atomSpan ⟨5523,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5523,by decide⟩ = (⟨2113941,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5523,by decide⟩ = (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5523_0_0j0
  · exact n5523_0_0j1
  · exact n5523_0_0j2
  · exact n5523_0_0j3
  · exact n5523_0_0j4
  · exact n5523_0_0j5
  · exact n5523_0_0j6
  · exact n5523_0_0j7
  · exact n5523_0_0j8
  · exact n5523_0_0j9
  · exact n5523_0_0j10
private theorem n5524_0_0j0 : SpanFeatureComponent (atomOwner ⟨5524,by decide⟩) 129 (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) (⟨91324177,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5524_0_0v (by simp) n5524_0_0t0
private theorem n5524_0_0j1 : SpanFeatureComponent (atomOwner ⟨5524,by decide⟩) 129 (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) (⟨91324177,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5524_0_0v (by simp) n5524_0_0t1
private theorem n5524_0_0j2 : SpanFeatureComponent (atomOwner ⟨5524,by decide⟩) 129 (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) (⟨91324177,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5524_0_0v (by simp) n5524_0_0t2
private theorem n5524_0_0j3 : SpanFeatureComponent (atomOwner ⟨5524,by decide⟩) 129 (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) (⟨91324177,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5524_0_0v (by simp) n5524_0_0t3
private theorem n5524_0_0j5 : SpanFeatureComponent (atomOwner ⟨5524,by decide⟩) 129 (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) (⟨91324177,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5524_0_0v (by simp) n5524_0_0t5
private theorem n5524_0_0j6 : SpanFeatureComponent (atomOwner ⟨5524,by decide⟩) 129 (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) (⟨91324177,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5524_0_0v (fun _ => activeSpan129) n5524_0_0t6
private theorem n5524_0_0j7 : SpanFeatureComponent (atomOwner ⟨5524,by decide⟩) 129 (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) (⟨91324177,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5524_0_0v (by simp) n5524_0_0t7
private theorem n5524_0_0j8 : SpanFeatureComponent (atomOwner ⟨5524,by decide⟩) 129 (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) (⟨91324177,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5524_0_0v (by simp) n5524_0_0t8
private theorem n5524_0_0j9 : SpanFeatureComponent (atomOwner ⟨5524,by decide⟩) 129 (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) (⟨91324177,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5524_0_0v (by simp) n5524_0_0t9
private theorem n5524_0_0j4 : SpanFeatureComponent (atomOwner ⟨5524,by decide⟩) 129 (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) (⟨91324177,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5524_valid endpointValue5525_valid endpointPass5524_4
private theorem n5524_0_0j10 : SpanFeatureComponent (atomOwner ⟨5524,by decide⟩) 129 (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) (⟨91324177,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5524_valid endpointValue5525_valid endpointPass5524_10
theorem atomReplay5524 : Numerics.SpanFeatureBounds (atomOwner ⟨5524,by decide⟩) (atomSpan ⟨5524,by decide⟩) (atomLeft ⟨5524,by decide⟩) (atomRight ⟨5524,by decide⟩) := by
  have hs : atomSpan ⟨5524,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5524,by decide⟩ = (⟨3652928099,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5524,by decide⟩ = (⟨91324177,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5524_0_0j0
  · exact n5524_0_0j1
  · exact n5524_0_0j2
  · exact n5524_0_0j3
  · exact n5524_0_0j4
  · exact n5524_0_0j5
  · exact n5524_0_0j6
  · exact n5524_0_0j7
  · exact n5524_0_0j8
  · exact n5524_0_0j9
  · exact n5524_0_0j10
private theorem n5525_0_0j0 : SpanFeatureComponent (atomOwner ⟨5525,by decide⟩) 129 (⟨91324177,141557760,by decide,by decide⟩ : ℚ) (⟨27059311,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5525_0_0v (by simp) n5525_0_0t0
private theorem n5525_0_0j1 : SpanFeatureComponent (atomOwner ⟨5525,by decide⟩) 129 (⟨91324177,141557760,by decide,by decide⟩ : ℚ) (⟨27059311,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5525_0_0v (by simp) n5525_0_0t1
private theorem n5525_0_0j2 : SpanFeatureComponent (atomOwner ⟨5525,by decide⟩) 129 (⟨91324177,141557760,by decide,by decide⟩ : ℚ) (⟨27059311,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5525_0_0v (by simp) n5525_0_0t2
private theorem n5525_0_0j3 : SpanFeatureComponent (atomOwner ⟨5525,by decide⟩) 129 (⟨91324177,141557760,by decide,by decide⟩ : ℚ) (⟨27059311,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5525_0_0v (by simp) n5525_0_0t3
private theorem n5525_0_0j5 : SpanFeatureComponent (atomOwner ⟨5525,by decide⟩) 129 (⟨91324177,141557760,by decide,by decide⟩ : ℚ) (⟨27059311,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5525_0_0v (by simp) n5525_0_0t5
private theorem n5525_0_0j6 : SpanFeatureComponent (atomOwner ⟨5525,by decide⟩) 129 (⟨91324177,141557760,by decide,by decide⟩ : ℚ) (⟨27059311,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5525_0_0v (fun _ => activeSpan129) n5525_0_0t6
private theorem n5525_0_0j7 : SpanFeatureComponent (atomOwner ⟨5525,by decide⟩) 129 (⟨91324177,141557760,by decide,by decide⟩ : ℚ) (⟨27059311,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5525_0_0v (by simp) n5525_0_0t7
private theorem n5525_0_0j8 : SpanFeatureComponent (atomOwner ⟨5525,by decide⟩) 129 (⟨91324177,141557760,by decide,by decide⟩ : ℚ) (⟨27059311,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5525_0_0v (by simp) n5525_0_0t8
private theorem n5525_0_0j9 : SpanFeatureComponent (atomOwner ⟨5525,by decide⟩) 129 (⟨91324177,141557760,by decide,by decide⟩ : ℚ) (⟨27059311,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5525_0_0v (by simp) n5525_0_0t9
private theorem n5525_0_0j4 : SpanFeatureComponent (atomOwner ⟨5525,by decide⟩) 129 (⟨91324177,141557760,by decide,by decide⟩ : ℚ) (⟨27059311,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5525_valid endpointValue5526_valid endpointPass5525_4
private theorem n5525_0_0j10 : SpanFeatureComponent (atomOwner ⟨5525,by decide⟩) 129 (⟨91324177,141557760,by decide,by decide⟩ : ℚ) (⟨27059311,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5525_valid endpointValue5526_valid endpointPass5525_10
theorem atomReplay5525 : Numerics.SpanFeatureBounds (atomOwner ⟨5525,by decide⟩) (atomSpan ⟨5525,by decide⟩) (atomLeft ⟨5525,by decide⟩) (atomRight ⟨5525,by decide⟩) := by
  have hs : atomSpan ⟨5525,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5525,by decide⟩ = (⟨91324177,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5525,by decide⟩ = (⟨27059311,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5525_0_0j0
  · exact n5525_0_0j1
  · exact n5525_0_0j2
  · exact n5525_0_0j3
  · exact n5525_0_0j4
  · exact n5525_0_0j5
  · exact n5525_0_0j6
  · exact n5525_0_0j7
  · exact n5525_0_0j8
  · exact n5525_0_0j9
  · exact n5525_0_0j10
private theorem n5526_0_0j0 : SpanFeatureComponent (atomOwner ⟨5526,by decide⟩) 129 (⟨27059311,41943040,by decide,by decide⟩ : ℚ) (⟨7134859,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5526_0_0v (by simp) n5526_0_0t0
private theorem n5526_0_0j1 : SpanFeatureComponent (atomOwner ⟨5526,by decide⟩) 129 (⟨27059311,41943040,by decide,by decide⟩ : ℚ) (⟨7134859,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5526_0_0v (by simp) n5526_0_0t1
private theorem n5526_0_0j2 : SpanFeatureComponent (atomOwner ⟨5526,by decide⟩) 129 (⟨27059311,41943040,by decide,by decide⟩ : ℚ) (⟨7134859,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5526_0_0v (by simp) n5526_0_0t2
private theorem n5526_0_0j3 : SpanFeatureComponent (atomOwner ⟨5526,by decide⟩) 129 (⟨27059311,41943040,by decide,by decide⟩ : ℚ) (⟨7134859,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5526_0_0v (by simp) n5526_0_0t3
private theorem n5526_0_0j5 : SpanFeatureComponent (atomOwner ⟨5526,by decide⟩) 129 (⟨27059311,41943040,by decide,by decide⟩ : ℚ) (⟨7134859,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5526_0_0v (by simp) n5526_0_0t5
private theorem n5526_0_0j6 : SpanFeatureComponent (atomOwner ⟨5526,by decide⟩) 129 (⟨27059311,41943040,by decide,by decide⟩ : ℚ) (⟨7134859,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5526_0_0v (fun _ => activeSpan129) n5526_0_0t6
private theorem n5526_0_0j7 : SpanFeatureComponent (atomOwner ⟨5526,by decide⟩) 129 (⟨27059311,41943040,by decide,by decide⟩ : ℚ) (⟨7134859,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5526_0_0v (by simp) n5526_0_0t7
private theorem n5526_0_0j8 : SpanFeatureComponent (atomOwner ⟨5526,by decide⟩) 129 (⟨27059311,41943040,by decide,by decide⟩ : ℚ) (⟨7134859,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5526_0_0v (by simp) n5526_0_0t8
private theorem n5526_0_0j9 : SpanFeatureComponent (atomOwner ⟨5526,by decide⟩) 129 (⟨27059311,41943040,by decide,by decide⟩ : ℚ) (⟨7134859,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5526_0_0v (by simp) n5526_0_0t9
private theorem n5526_0_0j4 : SpanFeatureComponent (atomOwner ⟨5526,by decide⟩) 129 (⟨27059311,41943040,by decide,by decide⟩ : ℚ) (⟨7134859,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5526_valid endpointValue5527_valid endpointPass5526_4
private theorem n5526_0_0j10 : SpanFeatureComponent (atomOwner ⟨5526,by decide⟩) 129 (⟨27059311,41943040,by decide,by decide⟩ : ℚ) (⟨7134859,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5526_valid endpointValue5527_valid endpointPass5526_10
theorem atomReplay5526 : Numerics.SpanFeatureBounds (atomOwner ⟨5526,by decide⟩) (atomSpan ⟨5526,by decide⟩) (atomLeft ⟨5526,by decide⟩) (atomRight ⟨5526,by decide⟩) := by
  have hs : atomSpan ⟨5526,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5526,by decide⟩ = (⟨27059311,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5526,by decide⟩ = (⟨7134859,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5526_0_0j0
  · exact n5526_0_0j1
  · exact n5526_0_0j2
  · exact n5526_0_0j3
  · exact n5526_0_0j4
  · exact n5526_0_0j5
  · exact n5526_0_0j6
  · exact n5526_0_0j7
  · exact n5526_0_0j8
  · exact n5526_0_0j9
  · exact n5526_0_0j10
private theorem n5527_0_0j0 : SpanFeatureComponent (atomOwner ⟨5527,by decide⟩) 129 (⟨7134859,11059200,by decide,by decide⟩ : ℚ) (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5527_0_0v (by simp) n5527_0_0t0
private theorem n5527_0_0j1 : SpanFeatureComponent (atomOwner ⟨5527,by decide⟩) 129 (⟨7134859,11059200,by decide,by decide⟩ : ℚ) (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5527_0_0v (by simp) n5527_0_0t1
private theorem n5527_0_0j2 : SpanFeatureComponent (atomOwner ⟨5527,by decide⟩) 129 (⟨7134859,11059200,by decide,by decide⟩ : ℚ) (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5527_0_0v (by simp) n5527_0_0t2
private theorem n5527_0_0j3 : SpanFeatureComponent (atomOwner ⟨5527,by decide⟩) 129 (⟨7134859,11059200,by decide,by decide⟩ : ℚ) (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5527_0_0v (by simp) n5527_0_0t3
private theorem n5527_0_0j5 : SpanFeatureComponent (atomOwner ⟨5527,by decide⟩) 129 (⟨7134859,11059200,by decide,by decide⟩ : ℚ) (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5527_0_0v (by simp) n5527_0_0t5
private theorem n5527_0_0j6 : SpanFeatureComponent (atomOwner ⟨5527,by decide⟩) 129 (⟨7134859,11059200,by decide,by decide⟩ : ℚ) (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5527_0_0v (fun _ => activeSpan129) n5527_0_0t6
private theorem n5527_0_0j7 : SpanFeatureComponent (atomOwner ⟨5527,by decide⟩) 129 (⟨7134859,11059200,by decide,by decide⟩ : ℚ) (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5527_0_0v (by simp) n5527_0_0t7
private theorem n5527_0_0j8 : SpanFeatureComponent (atomOwner ⟨5527,by decide⟩) 129 (⟨7134859,11059200,by decide,by decide⟩ : ℚ) (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5527_0_0v (by simp) n5527_0_0t8
private theorem n5527_0_0j9 : SpanFeatureComponent (atomOwner ⟨5527,by decide⟩) 129 (⟨7134859,11059200,by decide,by decide⟩ : ℚ) (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5527_0_0v (by simp) n5527_0_0t9
private theorem n5527_0_0j4 : SpanFeatureComponent (atomOwner ⟨5527,by decide⟩) 129 (⟨7134859,11059200,by decide,by decide⟩ : ℚ) (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5527_valid endpointValue5528_valid endpointPass5527_4
private theorem n5527_0_0j10 : SpanFeatureComponent (atomOwner ⟨5527,by decide⟩) 129 (⟨7134859,11059200,by decide,by decide⟩ : ℚ) (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5527_valid endpointValue5528_valid endpointPass5527_10
theorem atomReplay5527 : Numerics.SpanFeatureBounds (atomOwner ⟨5527,by decide⟩) (atomSpan ⟨5527,by decide⟩) (atomLeft ⟨5527,by decide⟩) (atomRight ⟨5527,by decide⟩) := by
  have hs : atomSpan ⟨5527,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5527,by decide⟩ = (⟨7134859,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5527,by decide⟩ = (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5527_0_0j0
  · exact n5527_0_0j1
  · exact n5527_0_0j2
  · exact n5527_0_0j3
  · exact n5527_0_0j4
  · exact n5527_0_0j5
  · exact n5527_0_0j6
  · exact n5527_0_0j7
  · exact n5527_0_0j8
  · exact n5527_0_0j9
  · exact n5527_0_0j10
private theorem n5528_0_0j0 : SpanFeatureComponent (atomOwner ⟨5528,by decide⟩) 129 (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) (⟨16912649,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5528_0_0v (by simp) n5528_0_0t0
private theorem n5528_0_0j1 : SpanFeatureComponent (atomOwner ⟨5528,by decide⟩) 129 (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) (⟨16912649,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5528_0_0v (by simp) n5528_0_0t1
private theorem n5528_0_0j2 : SpanFeatureComponent (atomOwner ⟨5528,by decide⟩) 129 (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) (⟨16912649,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5528_0_0v (by simp) n5528_0_0t2
private theorem n5528_0_0j3 : SpanFeatureComponent (atomOwner ⟨5528,by decide⟩) 129 (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) (⟨16912649,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5528_0_0v (by simp) n5528_0_0t3
private theorem n5528_0_0j5 : SpanFeatureComponent (atomOwner ⟨5528,by decide⟩) 129 (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) (⟨16912649,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5528_0_0v (by simp) n5528_0_0t5
private theorem n5528_0_0j6 : SpanFeatureComponent (atomOwner ⟨5528,by decide⟩) 129 (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) (⟨16912649,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5528_0_0v (fun _ => activeSpan129) n5528_0_0t6
private theorem n5528_0_0j7 : SpanFeatureComponent (atomOwner ⟨5528,by decide⟩) 129 (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) (⟨16912649,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5528_0_0v (by simp) n5528_0_0t7
private theorem n5528_0_0j8 : SpanFeatureComponent (atomOwner ⟨5528,by decide⟩) 129 (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) (⟨16912649,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5528_0_0v (by simp) n5528_0_0t8
private theorem n5528_0_0j9 : SpanFeatureComponent (atomOwner ⟨5528,by decide⟩) 129 (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) (⟨16912649,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5528_0_0v (by simp) n5528_0_0t9
private theorem n5528_0_0j4 : SpanFeatureComponent (atomOwner ⟨5528,by decide⟩) 129 (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) (⟨16912649,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5528_valid endpointValue5529_valid endpointPass5528_4
private theorem n5528_0_0j10 : SpanFeatureComponent (atomOwner ⟨5528,by decide⟩) 129 (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) (⟨16912649,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5528_valid endpointValue5529_valid endpointPass5528_10
theorem atomReplay5528 : Numerics.SpanFeatureBounds (atomOwner ⟨5528,by decide⟩) (atomSpan ⟨5528,by decide⟩) (atomLeft ⟨5528,by decide⟩) (atomRight ⟨5528,by decide⟩) := by
  have hs : atomSpan ⟨5528,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5528,by decide⟩ = (⟨3653089543,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5528,by decide⟩ = (⟨16912649,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5528_0_0j0
  · exact n5528_0_0j1
  · exact n5528_0_0j2
  · exact n5528_0_0j3
  · exact n5528_0_0j4
  · exact n5528_0_0j5
  · exact n5528_0_0j6
  · exact n5528_0_0j7
  · exact n5528_0_0j8
  · exact n5528_0_0j9
  · exact n5528_0_0j10
private theorem n5529_0_0j0 : SpanFeatureComponent (atomOwner ⟨5529,by decide⟩) 129 (⟨16912649,26214400,by decide,by decide⟩ : ℚ) (⟨146127029,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5529_0_0v (by simp) n5529_0_0t0
private theorem n5529_0_0j1 : SpanFeatureComponent (atomOwner ⟨5529,by decide⟩) 129 (⟨16912649,26214400,by decide,by decide⟩ : ℚ) (⟨146127029,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5529_0_0v (by simp) n5529_0_0t1
private theorem n5529_0_0j2 : SpanFeatureComponent (atomOwner ⟨5529,by decide⟩) 129 (⟨16912649,26214400,by decide,by decide⟩ : ℚ) (⟨146127029,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5529_0_0v (by simp) n5529_0_0t2
private theorem n5529_0_0j3 : SpanFeatureComponent (atomOwner ⟨5529,by decide⟩) 129 (⟨16912649,26214400,by decide,by decide⟩ : ℚ) (⟨146127029,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5529_0_0v (by simp) n5529_0_0t3
private theorem n5529_0_0j5 : SpanFeatureComponent (atomOwner ⟨5529,by decide⟩) 129 (⟨16912649,26214400,by decide,by decide⟩ : ℚ) (⟨146127029,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5529_0_0v (by simp) n5529_0_0t5
private theorem n5529_0_0j6 : SpanFeatureComponent (atomOwner ⟨5529,by decide⟩) 129 (⟨16912649,26214400,by decide,by decide⟩ : ℚ) (⟨146127029,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5529_0_0v (fun _ => activeSpan129) n5529_0_0t6
private theorem n5529_0_0j7 : SpanFeatureComponent (atomOwner ⟨5529,by decide⟩) 129 (⟨16912649,26214400,by decide,by decide⟩ : ℚ) (⟨146127029,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5529_0_0v (by simp) n5529_0_0t7
private theorem n5529_0_0j8 : SpanFeatureComponent (atomOwner ⟨5529,by decide⟩) 129 (⟨16912649,26214400,by decide,by decide⟩ : ℚ) (⟨146127029,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5529_0_0v (by simp) n5529_0_0t8
private theorem n5529_0_0j9 : SpanFeatureComponent (atomOwner ⟨5529,by decide⟩) 129 (⟨16912649,26214400,by decide,by decide⟩ : ℚ) (⟨146127029,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5529_0_0v (by simp) n5529_0_0t9
private theorem n5529_0_0j4 : SpanFeatureComponent (atomOwner ⟨5529,by decide⟩) 129 (⟨16912649,26214400,by decide,by decide⟩ : ℚ) (⟨146127029,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5529_valid endpointValue5530_valid endpointPass5529_4
private theorem n5529_0_0j10 : SpanFeatureComponent (atomOwner ⟨5529,by decide⟩) 129 (⟨16912649,26214400,by decide,by decide⟩ : ℚ) (⟨146127029,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5529_valid endpointValue5530_valid endpointPass5529_10
theorem atomReplay5529 : Numerics.SpanFeatureBounds (atomOwner ⟨5529,by decide⟩) (atomSpan ⟨5529,by decide⟩) (atomLeft ⟨5529,by decide⟩) (atomRight ⟨5529,by decide⟩) := by
  have hs : atomSpan ⟨5529,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5529,by decide⟩ = (⟨16912649,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5529,by decide⟩ = (⟨146127029,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5529_0_0j0
  · exact n5529_0_0j1
  · exact n5529_0_0j2
  · exact n5529_0_0j3
  · exact n5529_0_0j4
  · exact n5529_0_0j5
  · exact n5529_0_0j6
  · exact n5529_0_0j7
  · exact n5529_0_0j8
  · exact n5529_0_0j9
  · exact n5529_0_0j10
private theorem n5530_0_0j0 : SpanFeatureComponent (atomOwner ⟨5530,by decide⟩) 129 (⟨146127029,226492416,by decide,by decide⟩ : ℚ) (⟨11416313,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5530_0_0v (by simp) n5530_0_0t0
private theorem n5530_0_0j1 : SpanFeatureComponent (atomOwner ⟨5530,by decide⟩) 129 (⟨146127029,226492416,by decide,by decide⟩ : ℚ) (⟨11416313,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5530_0_0v (by simp) n5530_0_0t1
private theorem n5530_0_0j2 : SpanFeatureComponent (atomOwner ⟨5530,by decide⟩) 129 (⟨146127029,226492416,by decide,by decide⟩ : ℚ) (⟨11416313,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5530_0_0v (by simp) n5530_0_0t2
private theorem n5530_0_0j3 : SpanFeatureComponent (atomOwner ⟨5530,by decide⟩) 129 (⟨146127029,226492416,by decide,by decide⟩ : ℚ) (⟨11416313,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5530_0_0v (by simp) n5530_0_0t3
private theorem n5530_0_0j5 : SpanFeatureComponent (atomOwner ⟨5530,by decide⟩) 129 (⟨146127029,226492416,by decide,by decide⟩ : ℚ) (⟨11416313,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5530_0_0v (by simp) n5530_0_0t5
private theorem n5530_0_0j6 : SpanFeatureComponent (atomOwner ⟨5530,by decide⟩) 129 (⟨146127029,226492416,by decide,by decide⟩ : ℚ) (⟨11416313,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5530_0_0v (fun _ => activeSpan129) n5530_0_0t6
private theorem n5530_0_0j7 : SpanFeatureComponent (atomOwner ⟨5530,by decide⟩) 129 (⟨146127029,226492416,by decide,by decide⟩ : ℚ) (⟨11416313,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5530_0_0v (by simp) n5530_0_0t7
private theorem n5530_0_0j8 : SpanFeatureComponent (atomOwner ⟨5530,by decide⟩) 129 (⟨146127029,226492416,by decide,by decide⟩ : ℚ) (⟨11416313,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5530_0_0v (by simp) n5530_0_0t8
private theorem n5530_0_0j9 : SpanFeatureComponent (atomOwner ⟨5530,by decide⟩) 129 (⟨146127029,226492416,by decide,by decide⟩ : ℚ) (⟨11416313,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5530_0_0v (by simp) n5530_0_0t9
private theorem n5530_0_0j4 : SpanFeatureComponent (atomOwner ⟨5530,by decide⟩) 129 (⟨146127029,226492416,by decide,by decide⟩ : ℚ) (⟨11416313,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5530_valid endpointValue5531_valid endpointPass5530_4
private theorem n5530_0_0j10 : SpanFeatureComponent (atomOwner ⟨5530,by decide⟩) 129 (⟨146127029,226492416,by decide,by decide⟩ : ℚ) (⟨11416313,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5530_valid endpointValue5531_valid endpointPass5530_10
theorem atomReplay5530 : Numerics.SpanFeatureBounds (atomOwner ⟨5530,by decide⟩) (atomSpan ⟨5530,by decide⟩) (atomLeft ⟨5530,by decide⟩) (atomRight ⟨5530,by decide⟩) := by
  have hs : atomSpan ⟨5530,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5530,by decide⟩ = (⟨146127029,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5530,by decide⟩ = (⟨11416313,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5530_0_0j0
  · exact n5530_0_0j1
  · exact n5530_0_0j2
  · exact n5530_0_0j3
  · exact n5530_0_0j4
  · exact n5530_0_0j5
  · exact n5530_0_0j6
  · exact n5530_0_0j7
  · exact n5530_0_0j8
  · exact n5530_0_0j9
  · exact n5530_0_0j10
private theorem n5531_0_0j0 : SpanFeatureComponent (atomOwner ⟨5531,by decide⟩) 129 (⟨11416313,17694720,by decide,by decide⟩ : ℚ) (⟨135306129,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5531_0_0v (by simp) n5531_0_0t0
private theorem n5531_0_0j1 : SpanFeatureComponent (atomOwner ⟨5531,by decide⟩) 129 (⟨11416313,17694720,by decide,by decide⟩ : ℚ) (⟨135306129,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5531_0_0v (by simp) n5531_0_0t1
private theorem n5531_0_0j2 : SpanFeatureComponent (atomOwner ⟨5531,by decide⟩) 129 (⟨11416313,17694720,by decide,by decide⟩ : ℚ) (⟨135306129,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5531_0_0v (by simp) n5531_0_0t2
private theorem n5531_0_0j3 : SpanFeatureComponent (atomOwner ⟨5531,by decide⟩) 129 (⟨11416313,17694720,by decide,by decide⟩ : ℚ) (⟨135306129,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5531_0_0v (by simp) n5531_0_0t3
private theorem n5531_0_0j5 : SpanFeatureComponent (atomOwner ⟨5531,by decide⟩) 129 (⟨11416313,17694720,by decide,by decide⟩ : ℚ) (⟨135306129,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5531_0_0v (by simp) n5531_0_0t5
private theorem n5531_0_0j6 : SpanFeatureComponent (atomOwner ⟨5531,by decide⟩) 129 (⟨11416313,17694720,by decide,by decide⟩ : ℚ) (⟨135306129,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5531_0_0v (fun _ => activeSpan129) n5531_0_0t6
private theorem n5531_0_0j7 : SpanFeatureComponent (atomOwner ⟨5531,by decide⟩) 129 (⟨11416313,17694720,by decide,by decide⟩ : ℚ) (⟨135306129,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5531_0_0v (by simp) n5531_0_0t7
private theorem n5531_0_0j8 : SpanFeatureComponent (atomOwner ⟨5531,by decide⟩) 129 (⟨11416313,17694720,by decide,by decide⟩ : ℚ) (⟨135306129,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5531_0_0v (by simp) n5531_0_0t8
private theorem n5531_0_0j9 : SpanFeatureComponent (atomOwner ⟨5531,by decide⟩) 129 (⟨11416313,17694720,by decide,by decide⟩ : ℚ) (⟨135306129,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5531_0_0v (by simp) n5531_0_0t9
private theorem n5531_0_0j4 : SpanFeatureComponent (atomOwner ⟨5531,by decide⟩) 129 (⟨11416313,17694720,by decide,by decide⟩ : ℚ) (⟨135306129,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5531_valid endpointValue5532_valid endpointPass5531_4
private theorem n5531_0_0j10 : SpanFeatureComponent (atomOwner ⟨5531,by decide⟩) 129 (⟨11416313,17694720,by decide,by decide⟩ : ℚ) (⟨135306129,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5531_valid endpointValue5532_valid endpointPass5531_10
theorem atomReplay5531 : Numerics.SpanFeatureBounds (atomOwner ⟨5531,by decide⟩) (atomSpan ⟨5531,by decide⟩) (atomLeft ⟨5531,by decide⟩) (atomRight ⟨5531,by decide⟩) := by
  have hs : atomSpan ⟨5531,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5531,by decide⟩ = (⟨11416313,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5531,by decide⟩ = (⟨135306129,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5531_0_0j0
  · exact n5531_0_0j1
  · exact n5531_0_0j2
  · exact n5531_0_0j3
  · exact n5531_0_0j4
  · exact n5531_0_0j5
  · exact n5531_0_0j6
  · exact n5531_0_0j7
  · exact n5531_0_0j8
  · exact n5531_0_0j9
  · exact n5531_0_0j10
private theorem n5532_0_0j0 : SpanFeatureComponent (atomOwner ⟨5532,by decide⟩) 129 (⟨135306129,209715200,by decide,by decide⟩ : ℚ) (⟨456663961,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5532_0_0v (by simp) n5532_0_0t0
private theorem n5532_0_0j1 : SpanFeatureComponent (atomOwner ⟨5532,by decide⟩) 129 (⟨135306129,209715200,by decide,by decide⟩ : ℚ) (⟨456663961,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5532_0_0v (by simp) n5532_0_0t1
private theorem n5532_0_0j2 : SpanFeatureComponent (atomOwner ⟨5532,by decide⟩) 129 (⟨135306129,209715200,by decide,by decide⟩ : ℚ) (⟨456663961,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5532_0_0v (by simp) n5532_0_0t2
private theorem n5532_0_0j3 : SpanFeatureComponent (atomOwner ⟨5532,by decide⟩) 129 (⟨135306129,209715200,by decide,by decide⟩ : ℚ) (⟨456663961,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5532_0_0v (by simp) n5532_0_0t3
private theorem n5532_0_0j5 : SpanFeatureComponent (atomOwner ⟨5532,by decide⟩) 129 (⟨135306129,209715200,by decide,by decide⟩ : ℚ) (⟨456663961,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5532_0_0v (by simp) n5532_0_0t5
private theorem n5532_0_0j6 : SpanFeatureComponent (atomOwner ⟨5532,by decide⟩) 129 (⟨135306129,209715200,by decide,by decide⟩ : ℚ) (⟨456663961,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5532_0_0v (fun _ => activeSpan129) n5532_0_0t6
private theorem n5532_0_0j7 : SpanFeatureComponent (atomOwner ⟨5532,by decide⟩) 129 (⟨135306129,209715200,by decide,by decide⟩ : ℚ) (⟨456663961,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5532_0_0v (by simp) n5532_0_0t7
private theorem n5532_0_0j8 : SpanFeatureComponent (atomOwner ⟨5532,by decide⟩) 129 (⟨135306129,209715200,by decide,by decide⟩ : ℚ) (⟨456663961,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5532_0_0v (by simp) n5532_0_0t8
private theorem n5532_0_0j9 : SpanFeatureComponent (atomOwner ⟨5532,by decide⟩) 129 (⟨135306129,209715200,by decide,by decide⟩ : ℚ) (⟨456663961,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5532_0_0v (by simp) n5532_0_0t9
private theorem n5532_0_0j4 : SpanFeatureComponent (atomOwner ⟨5532,by decide⟩) 129 (⟨135306129,209715200,by decide,by decide⟩ : ℚ) (⟨456663961,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5532_valid endpointValue5533_valid endpointPass5532_4
private theorem n5532_0_0j10 : SpanFeatureComponent (atomOwner ⟨5532,by decide⟩) 129 (⟨135306129,209715200,by decide,by decide⟩ : ℚ) (⟨456663961,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5532_valid endpointValue5533_valid endpointPass5532_10
theorem atomReplay5532 : Numerics.SpanFeatureBounds (atomOwner ⟨5532,by decide⟩) (atomSpan ⟨5532,by decide⟩) (atomLeft ⟨5532,by decide⟩) (atomRight ⟨5532,by decide⟩) := by
  have hs : atomSpan ⟨5532,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5532,by decide⟩ = (⟨135306129,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5532,by decide⟩ = (⟨456663961,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5532_0_0j0
  · exact n5532_0_0j1
  · exact n5532_0_0j2
  · exact n5532_0_0j3
  · exact n5532_0_0j4
  · exact n5532_0_0j5
  · exact n5532_0_0j6
  · exact n5532_0_0j7
  · exact n5532_0_0j8
  · exact n5532_0_0j9
  · exact n5532_0_0j10
private theorem n5533_0_0j0 : SpanFeatureComponent (atomOwner ⟨5533,by decide⟩) 129 (⟨456663961,707788800,by decide,by decide⟩ : ℚ) (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5533_0_0v (by simp) n5533_0_0t0
private theorem n5533_0_0j1 : SpanFeatureComponent (atomOwner ⟨5533,by decide⟩) 129 (⟨456663961,707788800,by decide,by decide⟩ : ℚ) (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5533_0_0v (by simp) n5533_0_0t1
private theorem n5533_0_0j2 : SpanFeatureComponent (atomOwner ⟨5533,by decide⟩) 129 (⟨456663961,707788800,by decide,by decide⟩ : ℚ) (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5533_0_0v (by simp) n5533_0_0t2
private theorem n5533_0_0j3 : SpanFeatureComponent (atomOwner ⟨5533,by decide⟩) 129 (⟨456663961,707788800,by decide,by decide⟩ : ℚ) (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5533_0_0v (by simp) n5533_0_0t3
private theorem n5533_0_0j5 : SpanFeatureComponent (atomOwner ⟨5533,by decide⟩) 129 (⟨456663961,707788800,by decide,by decide⟩ : ℚ) (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5533_0_0v (by simp) n5533_0_0t5
private theorem n5533_0_0j6 : SpanFeatureComponent (atomOwner ⟨5533,by decide⟩) 129 (⟨456663961,707788800,by decide,by decide⟩ : ℚ) (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5533_0_0v (fun _ => activeSpan129) n5533_0_0t6
private theorem n5533_0_0j7 : SpanFeatureComponent (atomOwner ⟨5533,by decide⟩) 129 (⟨456663961,707788800,by decide,by decide⟩ : ℚ) (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5533_0_0v (by simp) n5533_0_0t7
private theorem n5533_0_0j8 : SpanFeatureComponent (atomOwner ⟨5533,by decide⟩) 129 (⟨456663961,707788800,by decide,by decide⟩ : ℚ) (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5533_0_0v (by simp) n5533_0_0t8
private theorem n5533_0_0j9 : SpanFeatureComponent (atomOwner ⟨5533,by decide⟩) 129 (⟨456663961,707788800,by decide,by decide⟩ : ℚ) (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5533_0_0v (by simp) n5533_0_0t9
private theorem n5533_0_0j4 : SpanFeatureComponent (atomOwner ⟨5533,by decide⟩) 129 (⟨456663961,707788800,by decide,by decide⟩ : ℚ) (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5533_valid endpointValue5534_valid endpointPass5533_4
private theorem n5533_0_0j10 : SpanFeatureComponent (atomOwner ⟨5533,by decide⟩) 129 (⟨456663961,707788800,by decide,by decide⟩ : ℚ) (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5533_valid endpointValue5534_valid endpointPass5533_10
theorem atomReplay5533 : Numerics.SpanFeatureBounds (atomOwner ⟨5533,by decide⟩) (atomSpan ⟨5533,by decide⟩) (atomLeft ⟨5533,by decide⟩) (atomRight ⟨5533,by decide⟩) := by
  have hs : atomSpan ⟨5533,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5533,by decide⟩ = (⟨456663961,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5533,by decide⟩ = (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5533_0_0j0
  · exact n5533_0_0j1
  · exact n5533_0_0j2
  · exact n5533_0_0j3
  · exact n5533_0_0j4
  · exact n5533_0_0j5
  · exact n5533_0_0j6
  · exact n5533_0_0j7
  · exact n5533_0_0j8
  · exact n5533_0_0j9
  · exact n5533_0_0j10
private theorem n5534_0_0j0 : SpanFeatureComponent (atomOwner ⟨5534,by decide⟩) 129 (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) (⟨6607,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5534_0_0v (by simp) n5534_0_0t0
private theorem n5534_0_0j1 : SpanFeatureComponent (atomOwner ⟨5534,by decide⟩) 129 (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) (⟨6607,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5534_0_0v (by simp) n5534_0_0t1
private theorem n5534_0_0j2 : SpanFeatureComponent (atomOwner ⟨5534,by decide⟩) 129 (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) (⟨6607,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5534_0_0v (by simp) n5534_0_0t2
private theorem n5534_0_0j3 : SpanFeatureComponent (atomOwner ⟨5534,by decide⟩) 129 (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) (⟨6607,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5534_0_0v (by simp) n5534_0_0t3
private theorem n5534_0_0j5 : SpanFeatureComponent (atomOwner ⟨5534,by decide⟩) 129 (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) (⟨6607,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5534_0_0v (by simp) n5534_0_0t5
private theorem n5534_0_0j6 : SpanFeatureComponent (atomOwner ⟨5534,by decide⟩) 129 (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) (⟨6607,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5534_0_0v (fun _ => activeSpan129) n5534_0_0t6
private theorem n5534_0_0j7 : SpanFeatureComponent (atomOwner ⟨5534,by decide⟩) 129 (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) (⟨6607,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5534_0_0v (by simp) n5534_0_0t7
private theorem n5534_0_0j8 : SpanFeatureComponent (atomOwner ⟨5534,by decide⟩) 129 (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) (⟨6607,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5534_0_0v (by simp) n5534_0_0t8
private theorem n5534_0_0j9 : SpanFeatureComponent (atomOwner ⟨5534,by decide⟩) 129 (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) (⟨6607,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5534_0_0v (by simp) n5534_0_0t9
private theorem n5534_0_0j4 : SpanFeatureComponent (atomOwner ⟨5534,by decide⟩) 129 (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) (⟨6607,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5534_valid endpointValue5535_valid endpointPass5534_4
private theorem n5534_0_0j10 : SpanFeatureComponent (atomOwner ⟨5534,by decide⟩) 129 (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) (⟨6607,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5534_valid endpointValue5535_valid endpointPass5534_10
theorem atomReplay5534 : Numerics.SpanFeatureBounds (atomOwner ⟨5534,by decide⟩) (atomSpan ⟨5534,by decide⟩) (atomLeft ⟨5534,by decide⟩) (atomRight ⟨5534,by decide⟩) := by
  have hs : atomSpan ⟨5534,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5534,by decide⟩ = (⟨3653358769,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5534,by decide⟩ = (⟨6607,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5534_0_0j0
  · exact n5534_0_0j1
  · exact n5534_0_0j2
  · exact n5534_0_0j3
  · exact n5534_0_0j4
  · exact n5534_0_0j5
  · exact n5534_0_0j6
  · exact n5534_0_0j7
  · exact n5534_0_0j8
  · exact n5534_0_0j9
  · exact n5534_0_0j10
private theorem n5535_0_0j0 : SpanFeatureComponent (atomOwner ⟨5535,by decide⟩) 129 (⟨6607,10240,by decide,by decide⟩ : ℚ) (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5535_0_0v (by simp) n5535_0_0t0
private theorem n5535_0_0j1 : SpanFeatureComponent (atomOwner ⟨5535,by decide⟩) 129 (⟨6607,10240,by decide,by decide⟩ : ℚ) (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5535_0_0v (by simp) n5535_0_0t1
private theorem n5535_0_0j2 : SpanFeatureComponent (atomOwner ⟨5535,by decide⟩) 129 (⟨6607,10240,by decide,by decide⟩ : ℚ) (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5535_0_0v (by simp) n5535_0_0t2
private theorem n5535_0_0j3 : SpanFeatureComponent (atomOwner ⟨5535,by decide⟩) 129 (⟨6607,10240,by decide,by decide⟩ : ℚ) (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5535_0_0v (by simp) n5535_0_0t3
private theorem n5535_0_0j5 : SpanFeatureComponent (atomOwner ⟨5535,by decide⟩) 129 (⟨6607,10240,by decide,by decide⟩ : ℚ) (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5535_0_0v (by simp) n5535_0_0t5
private theorem n5535_0_0j6 : SpanFeatureComponent (atomOwner ⟨5535,by decide⟩) 129 (⟨6607,10240,by decide,by decide⟩ : ℚ) (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5535_0_0v (fun _ => activeSpan129) n5535_0_0t6
private theorem n5535_0_0j7 : SpanFeatureComponent (atomOwner ⟨5535,by decide⟩) 129 (⟨6607,10240,by decide,by decide⟩ : ℚ) (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5535_0_0v (by simp) n5535_0_0t7
private theorem n5535_0_0j8 : SpanFeatureComponent (atomOwner ⟨5535,by decide⟩) 129 (⟨6607,10240,by decide,by decide⟩ : ℚ) (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5535_0_0v (by simp) n5535_0_0t8
private theorem n5535_0_0j9 : SpanFeatureComponent (atomOwner ⟨5535,by decide⟩) 129 (⟨6607,10240,by decide,by decide⟩ : ℚ) (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5535_0_0v (by simp) n5535_0_0t9
private theorem n5535_0_0j4 : SpanFeatureComponent (atomOwner ⟨5535,by decide⟩) 129 (⟨6607,10240,by decide,by decide⟩ : ℚ) (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5535_valid endpointValue5536_valid endpointPass5535_4
private theorem n5535_0_0j10 : SpanFeatureComponent (atomOwner ⟨5535,by decide⟩) 129 (⟨6607,10240,by decide,by decide⟩ : ℚ) (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5535_valid endpointValue5536_valid endpointPass5535_10
theorem atomReplay5535 : Numerics.SpanFeatureBounds (atomOwner ⟨5535,by decide⟩) (atomSpan ⟨5535,by decide⟩) (atomLeft ⟨5535,by decide⟩) (atomRight ⟨5535,by decide⟩) := by
  have hs : atomSpan ⟨5535,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5535,by decide⟩ = (⟨6607,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5535,by decide⟩ = (⟨730691107,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5535_0_0j0
  · exact n5535_0_0j1
  · exact n5535_0_0j2
  · exact n5535_0_0j3
  · exact n5535_0_0j4
  · exact n5535_0_0j5
  · exact n5535_0_0j6
  · exact n5535_0_0j7
  · exact n5535_0_0j8
  · exact n5535_0_0j9
  · exact n5535_0_0j10

theorem replayPart172 : CoversIndices AtomReplayed 5504 5536 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5504 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5504
  · intro h
    exact atomReplay5505
  · intro h
    exact atomReplay5506
  · intro h
    exact atomReplay5507
  · intro h
    exact atomReplay5508
  · intro h
    exact atomReplay5509
  · intro h
    exact atomReplay5510
  · intro h
    exact atomReplay5511
  · intro h
    exact atomReplay5512
  · intro h
    exact atomReplay5513
  · intro h
    exact atomReplay5514
  · intro h
    exact atomReplay5515
  · intro h
    exact atomReplay5516
  · intro h
    exact atomReplay5517
  · intro h
    exact atomReplay5518
  · intro h
    exact atomReplay5519
  · intro h
    exact atomReplay5520
  · intro h
    exact atomReplay5521
  · intro h
    exact atomReplay5522
  · intro h
    exact atomReplay5523
  · intro h
    exact atomReplay5524
  · intro h
    exact atomReplay5525
  · intro h
    exact atomReplay5526
  · intro h
    exact atomReplay5527
  · intro h
    exact atomReplay5528
  · intro h
    exact atomReplay5529
  · intro h
    exact atomReplay5530
  · intro h
    exact atomReplay5531
  · intro h
    exact atomReplay5532
  · intro h
    exact atomReplay5533
  · intro h
    exact atomReplay5534
  · intro h
    exact atomReplay5535
end Frankl.CertificateFeature
