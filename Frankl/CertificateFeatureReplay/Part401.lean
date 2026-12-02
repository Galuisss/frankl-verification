import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part401
import Frankl.CertificateFeatureReplay.Part399
import Frankl.CertificateActiveSets.Part036
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part039
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12832_0_0j0 : SpanFeatureComponent (atomOwner ⟨12832,by decide⟩) 144 (⟨102081017,141557760,by decide,by decide⟩ : ℚ) (⟨295387,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12832_0_0v (by simp) n12832_0_0t0
private theorem n12832_0_0j1 : SpanFeatureComponent (atomOwner ⟨12832,by decide⟩) 144 (⟨102081017,141557760,by decide,by decide⟩ : ℚ) (⟨295387,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12832_0_0v (by simp) n12832_0_0t1
private theorem n12832_0_0j2 : SpanFeatureComponent (atomOwner ⟨12832,by decide⟩) 144 (⟨102081017,141557760,by decide,by decide⟩ : ℚ) (⟨295387,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12832_0_0v (by simp) n12832_0_0t2
private theorem n12832_0_0j3 : SpanFeatureComponent (atomOwner ⟨12832,by decide⟩) 144 (⟨102081017,141557760,by decide,by decide⟩ : ℚ) (⟨295387,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12832_0_0v (by simp) n12832_0_0t3
private theorem n12832_0_0j5 : SpanFeatureComponent (atomOwner ⟨12832,by decide⟩) 144 (⟨102081017,141557760,by decide,by decide⟩ : ℚ) (⟨295387,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12832_0_0v (by simp) n12832_0_0t5
private theorem n12832_0_0j6 : SpanFeatureComponent (atomOwner ⟨12832,by decide⟩) 144 (⟨102081017,141557760,by decide,by decide⟩ : ℚ) (⟨295387,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12832_0_0v (fun _ => activeSpan144) n12832_0_0t6
private theorem n12832_0_0j7 : SpanFeatureComponent (atomOwner ⟨12832,by decide⟩) 144 (⟨102081017,141557760,by decide,by decide⟩ : ℚ) (⟨295387,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12832_0_0v (by simp) n12832_0_0t7
private theorem n12832_0_0j8 : SpanFeatureComponent (atomOwner ⟨12832,by decide⟩) 144 (⟨102081017,141557760,by decide,by decide⟩ : ℚ) (⟨295387,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12832_0_0v (by simp) n12832_0_0t8
private theorem n12832_0_0j9 : SpanFeatureComponent (atomOwner ⟨12832,by decide⟩) 144 (⟨102081017,141557760,by decide,by decide⟩ : ℚ) (⟨295387,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12832_0_0v (by simp) n12832_0_0t9
private theorem n12832_0_0j4 : SpanFeatureComponent (atomOwner ⟨12832,by decide⟩) 144 (⟨102081017,141557760,by decide,by decide⟩ : ℚ) (⟨295387,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12832_valid endpointValue12833_valid endpointPass12832_4
private theorem n12832_0_0j10 : SpanFeatureComponent (atomOwner ⟨12832,by decide⟩) 144 (⟨102081017,141557760,by decide,by decide⟩ : ℚ) (⟨295387,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12832_valid endpointValue12833_valid endpointPass12832_10
theorem atomReplay12832 : Numerics.SpanFeatureBounds (atomOwner ⟨12832,by decide⟩) (atomSpan ⟨12832,by decide⟩) (atomLeft ⟨12832,by decide⟩) (atomRight ⟨12832,by decide⟩) := by
  have hs : atomSpan ⟨12832,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12832,by decide⟩ = (⟨102081017,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12832,by decide⟩ = (⟨295387,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12832_0_0j0
  · exact n12832_0_0j1
  · exact n12832_0_0j2
  · exact n12832_0_0j3
  · exact n12832_0_0j4
  · exact n12832_0_0j5
  · exact n12832_0_0j6
  · exact n12832_0_0j7
  · exact n12832_0_0j8
  · exact n12832_0_0j9
  · exact n12832_0_0j10
private theorem n12833_0_0j0 : SpanFeatureComponent (atomOwner ⟨12833,by decide⟩) 144 (⟨295387,409600,by decide,by decide⟩ : ℚ) (⟨510452603,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12833_0_0v (by simp) n12833_0_0t0
private theorem n12833_0_0j1 : SpanFeatureComponent (atomOwner ⟨12833,by decide⟩) 144 (⟨295387,409600,by decide,by decide⟩ : ℚ) (⟨510452603,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12833_0_0v (by simp) n12833_0_0t1
private theorem n12833_0_0j2 : SpanFeatureComponent (atomOwner ⟨12833,by decide⟩) 144 (⟨295387,409600,by decide,by decide⟩ : ℚ) (⟨510452603,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12833_0_0v (by simp) n12833_0_0t2
private theorem n12833_0_0j3 : SpanFeatureComponent (atomOwner ⟨12833,by decide⟩) 144 (⟨295387,409600,by decide,by decide⟩ : ℚ) (⟨510452603,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12833_0_0v (by simp) n12833_0_0t3
private theorem n12833_0_0j5 : SpanFeatureComponent (atomOwner ⟨12833,by decide⟩) 144 (⟨295387,409600,by decide,by decide⟩ : ℚ) (⟨510452603,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12833_0_0v (by simp) n12833_0_0t5
private theorem n12833_0_0j6 : SpanFeatureComponent (atomOwner ⟨12833,by decide⟩) 144 (⟨295387,409600,by decide,by decide⟩ : ℚ) (⟨510452603,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12833_0_0v (fun _ => activeSpan144) n12833_0_0t6
private theorem n12833_0_0j7 : SpanFeatureComponent (atomOwner ⟨12833,by decide⟩) 144 (⟨295387,409600,by decide,by decide⟩ : ℚ) (⟨510452603,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12833_0_0v (by simp) n12833_0_0t7
private theorem n12833_0_0j8 : SpanFeatureComponent (atomOwner ⟨12833,by decide⟩) 144 (⟨295387,409600,by decide,by decide⟩ : ℚ) (⟨510452603,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12833_0_0v (by simp) n12833_0_0t8
private theorem n12833_0_0j9 : SpanFeatureComponent (atomOwner ⟨12833,by decide⟩) 144 (⟨295387,409600,by decide,by decide⟩ : ℚ) (⟨510452603,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12833_0_0v (by simp) n12833_0_0t9
private theorem n12833_0_0j4 : SpanFeatureComponent (atomOwner ⟨12833,by decide⟩) 144 (⟨295387,409600,by decide,by decide⟩ : ℚ) (⟨510452603,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12833_valid endpointValue12834_valid endpointPass12833_4
private theorem n12833_0_0j10 : SpanFeatureComponent (atomOwner ⟨12833,by decide⟩) 144 (⟨295387,409600,by decide,by decide⟩ : ℚ) (⟨510452603,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12833_valid endpointValue12834_valid endpointPass12833_10
theorem atomReplay12833 : Numerics.SpanFeatureBounds (atomOwner ⟨12833,by decide⟩) (atomSpan ⟨12833,by decide⟩) (atomLeft ⟨12833,by decide⟩) (atomRight ⟨12833,by decide⟩) := by
  have hs : atomSpan ⟨12833,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12833,by decide⟩ = (⟨295387,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12833,by decide⟩ = (⟨510452603,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12833_0_0j0
  · exact n12833_0_0j1
  · exact n12833_0_0j2
  · exact n12833_0_0j3
  · exact n12833_0_0j4
  · exact n12833_0_0j5
  · exact n12833_0_0j6
  · exact n12833_0_0j7
  · exact n12833_0_0j8
  · exact n12833_0_0j9
  · exact n12833_0_0j10
private theorem n12834_0_0j0 : SpanFeatureComponent (atomOwner ⟨12834,by decide⟩) 144 (⟨510452603,707788800,by decide,by decide⟩ : ℚ) (⟨12761917,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12834_0_0v (by simp) n12834_0_0t0
private theorem n12834_0_0j1 : SpanFeatureComponent (atomOwner ⟨12834,by decide⟩) 144 (⟨510452603,707788800,by decide,by decide⟩ : ℚ) (⟨12761917,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12834_0_0v (by simp) n12834_0_0t1
private theorem n12834_0_0j2 : SpanFeatureComponent (atomOwner ⟨12834,by decide⟩) 144 (⟨510452603,707788800,by decide,by decide⟩ : ℚ) (⟨12761917,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12834_0_0v (by simp) n12834_0_0t2
private theorem n12834_0_0j3 : SpanFeatureComponent (atomOwner ⟨12834,by decide⟩) 144 (⟨510452603,707788800,by decide,by decide⟩ : ℚ) (⟨12761917,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12834_0_0v (by simp) n12834_0_0t3
private theorem n12834_0_0j5 : SpanFeatureComponent (atomOwner ⟨12834,by decide⟩) 144 (⟨510452603,707788800,by decide,by decide⟩ : ℚ) (⟨12761917,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12834_0_0v (by simp) n12834_0_0t5
private theorem n12834_0_0j6 : SpanFeatureComponent (atomOwner ⟨12834,by decide⟩) 144 (⟨510452603,707788800,by decide,by decide⟩ : ℚ) (⟨12761917,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12834_0_0v (fun _ => activeSpan144) n12834_0_0t6
private theorem n12834_0_0j7 : SpanFeatureComponent (atomOwner ⟨12834,by decide⟩) 144 (⟨510452603,707788800,by decide,by decide⟩ : ℚ) (⟨12761917,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12834_0_0v (by simp) n12834_0_0t7
private theorem n12834_0_0j8 : SpanFeatureComponent (atomOwner ⟨12834,by decide⟩) 144 (⟨510452603,707788800,by decide,by decide⟩ : ℚ) (⟨12761917,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12834_0_0v (by simp) n12834_0_0t8
private theorem n12834_0_0j9 : SpanFeatureComponent (atomOwner ⟨12834,by decide⟩) 144 (⟨510452603,707788800,by decide,by decide⟩ : ℚ) (⟨12761917,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12834_0_0v (by simp) n12834_0_0t9
private theorem n12834_0_0j4 : SpanFeatureComponent (atomOwner ⟨12834,by decide⟩) 144 (⟨510452603,707788800,by decide,by decide⟩ : ℚ) (⟨12761917,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12834_valid endpointValue12835_valid endpointPass12834_4
private theorem n12834_0_0j10 : SpanFeatureComponent (atomOwner ⟨12834,by decide⟩) 144 (⟨510452603,707788800,by decide,by decide⟩ : ℚ) (⟨12761917,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12834_valid endpointValue12835_valid endpointPass12834_10
theorem atomReplay12834 : Numerics.SpanFeatureBounds (atomOwner ⟨12834,by decide⟩) (atomSpan ⟨12834,by decide⟩) (atomLeft ⟨12834,by decide⟩) (atomRight ⟨12834,by decide⟩) := by
  have hs : atomSpan ⟨12834,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12834,by decide⟩ = (⟨510452603,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12834,by decide⟩ = (⟨12761917,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12834_0_0j0
  · exact n12834_0_0j1
  · exact n12834_0_0j2
  · exact n12834_0_0j3
  · exact n12834_0_0j4
  · exact n12834_0_0j5
  · exact n12834_0_0j6
  · exact n12834_0_0j7
  · exact n12834_0_0j8
  · exact n12834_0_0j9
  · exact n12834_0_0j10
private theorem n12835_0_0j0 : SpanFeatureComponent (atomOwner ⟨12835,by decide⟩) 144 (⟨12761917,17694720,by decide,by decide⟩ : ℚ) (⟨18907443,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12835_0_0v (by simp) n12835_0_0t0
private theorem n12835_0_0j1 : SpanFeatureComponent (atomOwner ⟨12835,by decide⟩) 144 (⟨12761917,17694720,by decide,by decide⟩ : ℚ) (⟨18907443,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12835_0_0v (by simp) n12835_0_0t1
private theorem n12835_0_0j2 : SpanFeatureComponent (atomOwner ⟨12835,by decide⟩) 144 (⟨12761917,17694720,by decide,by decide⟩ : ℚ) (⟨18907443,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12835_0_0v (by simp) n12835_0_0t2
private theorem n12835_0_0j3 : SpanFeatureComponent (atomOwner ⟨12835,by decide⟩) 144 (⟨12761917,17694720,by decide,by decide⟩ : ℚ) (⟨18907443,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12835_0_0v (by simp) n12835_0_0t3
private theorem n12835_0_0j5 : SpanFeatureComponent (atomOwner ⟨12835,by decide⟩) 144 (⟨12761917,17694720,by decide,by decide⟩ : ℚ) (⟨18907443,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12835_0_0v (by simp) n12835_0_0t5
private theorem n12835_0_0j6 : SpanFeatureComponent (atomOwner ⟨12835,by decide⟩) 144 (⟨12761917,17694720,by decide,by decide⟩ : ℚ) (⟨18907443,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12835_0_0v (fun _ => activeSpan144) n12835_0_0t6
private theorem n12835_0_0j7 : SpanFeatureComponent (atomOwner ⟨12835,by decide⟩) 144 (⟨12761917,17694720,by decide,by decide⟩ : ℚ) (⟨18907443,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12835_0_0v (by simp) n12835_0_0t7
private theorem n12835_0_0j8 : SpanFeatureComponent (atomOwner ⟨12835,by decide⟩) 144 (⟨12761917,17694720,by decide,by decide⟩ : ℚ) (⟨18907443,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12835_0_0v (by simp) n12835_0_0t8
private theorem n12835_0_0j9 : SpanFeatureComponent (atomOwner ⟨12835,by decide⟩) 144 (⟨12761917,17694720,by decide,by decide⟩ : ℚ) (⟨18907443,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12835_0_0v (by simp) n12835_0_0t9
private theorem n12835_0_0j4 : SpanFeatureComponent (atomOwner ⟨12835,by decide⟩) 144 (⟨12761917,17694720,by decide,by decide⟩ : ℚ) (⟨18907443,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12835_valid endpointValue12836_valid endpointPass12835_4
private theorem n12835_0_0j10 : SpanFeatureComponent (atomOwner ⟨12835,by decide⟩) 144 (⟨12761917,17694720,by decide,by decide⟩ : ℚ) (⟨18907443,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12835_valid endpointValue12836_valid endpointPass12835_10
theorem atomReplay12835 : Numerics.SpanFeatureBounds (atomOwner ⟨12835,by decide⟩) (atomSpan ⟨12835,by decide⟩) (atomLeft ⟨12835,by decide⟩) (atomRight ⟨12835,by decide⟩) := by
  have hs : atomSpan ⟨12835,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12835,by decide⟩ = (⟨12761917,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12835,by decide⟩ = (⟨18907443,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12835_0_0j0
  · exact n12835_0_0j1
  · exact n12835_0_0j2
  · exact n12835_0_0j3
  · exact n12835_0_0j4
  · exact n12835_0_0j5
  · exact n12835_0_0j6
  · exact n12835_0_0j7
  · exact n12835_0_0j8
  · exact n12835_0_0j9
  · exact n12835_0_0j10
private theorem n12836_0_0j0 : SpanFeatureComponent (atomOwner ⟨12836,by decide⟩) 144 (⟨18907443,26214400,by decide,by decide⟩ : ℚ) (⟨779,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12836_0_0v (by simp) n12836_0_0t0
private theorem n12836_0_0j1 : SpanFeatureComponent (atomOwner ⟨12836,by decide⟩) 144 (⟨18907443,26214400,by decide,by decide⟩ : ℚ) (⟨779,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12836_0_0v (by simp) n12836_0_0t1
private theorem n12836_0_0j2 : SpanFeatureComponent (atomOwner ⟨12836,by decide⟩) 144 (⟨18907443,26214400,by decide,by decide⟩ : ℚ) (⟨779,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12836_0_0v (by simp) n12836_0_0t2
private theorem n12836_0_0j3 : SpanFeatureComponent (atomOwner ⟨12836,by decide⟩) 144 (⟨18907443,26214400,by decide,by decide⟩ : ℚ) (⟨779,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12836_0_0v (by simp) n12836_0_0t3
private theorem n12836_0_0j5 : SpanFeatureComponent (atomOwner ⟨12836,by decide⟩) 144 (⟨18907443,26214400,by decide,by decide⟩ : ℚ) (⟨779,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12836_0_0v (by simp) n12836_0_0t5
private theorem n12836_0_0j6 : SpanFeatureComponent (atomOwner ⟨12836,by decide⟩) 144 (⟨18907443,26214400,by decide,by decide⟩ : ℚ) (⟨779,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12836_0_0v (fun _ => activeSpan144) n12836_0_0t6
private theorem n12836_0_0j7 : SpanFeatureComponent (atomOwner ⟨12836,by decide⟩) 144 (⟨18907443,26214400,by decide,by decide⟩ : ℚ) (⟨779,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12836_0_0v (by simp) n12836_0_0t7
private theorem n12836_0_0j8 : SpanFeatureComponent (atomOwner ⟨12836,by decide⟩) 144 (⟨18907443,26214400,by decide,by decide⟩ : ℚ) (⟨779,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12836_0_0v (by simp) n12836_0_0t8
private theorem n12836_0_0j9 : SpanFeatureComponent (atomOwner ⟨12836,by decide⟩) 144 (⟨18907443,26214400,by decide,by decide⟩ : ℚ) (⟨779,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12836_0_0v (by simp) n12836_0_0t9
private theorem n12836_0_0j4 : SpanFeatureComponent (atomOwner ⟨12836,by decide⟩) 144 (⟨18907443,26214400,by decide,by decide⟩ : ℚ) (⟨779,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12836_valid endpointValue12837_valid endpointPass12836_4
private theorem n12836_0_0j10 : SpanFeatureComponent (atomOwner ⟨12836,by decide⟩) 144 (⟨18907443,26214400,by decide,by decide⟩ : ℚ) (⟨779,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12836_valid endpointValue12837_valid endpointPass12836_10
theorem atomReplay12836 : Numerics.SpanFeatureBounds (atomOwner ⟨12836,by decide⟩) (atomSpan ⟨12836,by decide⟩) (atomLeft ⟨12836,by decide⟩) (atomRight ⟨12836,by decide⟩) := by
  have hs : atomSpan ⟨12836,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12836,by decide⟩ = (⟨18907443,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12836,by decide⟩ = (⟨779,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12836_0_0j0
  · exact n12836_0_0j1
  · exact n12836_0_0j2
  · exact n12836_0_0j3
  · exact n12836_0_0j4
  · exact n12836_0_0j5
  · exact n12836_0_0j6
  · exact n12836_0_0j7
  · exact n12836_0_0j8
  · exact n12836_0_0j9
  · exact n12836_0_0j10
private theorem n12837_0_0j0 : SpanFeatureComponent (atomOwner ⟨12837,by decide⟩) 144 (⟨779,1080,by decide,by decide⟩ : ℚ) (⟨510550111,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12837_0_0v (by simp) n12837_0_0t0
private theorem n12837_0_0j1 : SpanFeatureComponent (atomOwner ⟨12837,by decide⟩) 144 (⟨779,1080,by decide,by decide⟩ : ℚ) (⟨510550111,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12837_0_0v (by simp) n12837_0_0t1
private theorem n12837_0_0j2 : SpanFeatureComponent (atomOwner ⟨12837,by decide⟩) 144 (⟨779,1080,by decide,by decide⟩ : ℚ) (⟨510550111,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12837_0_0v (by simp) n12837_0_0t2
private theorem n12837_0_0j3 : SpanFeatureComponent (atomOwner ⟨12837,by decide⟩) 144 (⟨779,1080,by decide,by decide⟩ : ℚ) (⟨510550111,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12837_0_0v (by simp) n12837_0_0t3
private theorem n12837_0_0j5 : SpanFeatureComponent (atomOwner ⟨12837,by decide⟩) 144 (⟨779,1080,by decide,by decide⟩ : ℚ) (⟨510550111,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12837_0_0v (by simp) n12837_0_0t5
private theorem n12837_0_0j6 : SpanFeatureComponent (atomOwner ⟨12837,by decide⟩) 144 (⟨779,1080,by decide,by decide⟩ : ℚ) (⟨510550111,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12837_0_0v (fun _ => activeSpan144) n12837_0_0t6
private theorem n12837_0_0j7 : SpanFeatureComponent (atomOwner ⟨12837,by decide⟩) 144 (⟨779,1080,by decide,by decide⟩ : ℚ) (⟨510550111,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12837_0_0v (by simp) n12837_0_0t7
private theorem n12837_0_0j8 : SpanFeatureComponent (atomOwner ⟨12837,by decide⟩) 144 (⟨779,1080,by decide,by decide⟩ : ℚ) (⟨510550111,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12837_0_0v (by simp) n12837_0_0t8
private theorem n12837_0_0j9 : SpanFeatureComponent (atomOwner ⟨12837,by decide⟩) 144 (⟨779,1080,by decide,by decide⟩ : ℚ) (⟨510550111,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12837_0_0v (by simp) n12837_0_0t9
private theorem n12837_0_0j4 : SpanFeatureComponent (atomOwner ⟨12837,by decide⟩) 144 (⟨779,1080,by decide,by decide⟩ : ℚ) (⟨510550111,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12837_valid endpointValue12838_valid endpointPass12837_4
private theorem n12837_0_0j10 : SpanFeatureComponent (atomOwner ⟨12837,by decide⟩) 144 (⟨779,1080,by decide,by decide⟩ : ℚ) (⟨510550111,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12837_valid endpointValue12838_valid endpointPass12837_10
theorem atomReplay12837 : Numerics.SpanFeatureBounds (atomOwner ⟨12837,by decide⟩) (atomSpan ⟨12837,by decide⟩) (atomLeft ⟨12837,by decide⟩) (atomRight ⟨12837,by decide⟩) := by
  have hs : atomSpan ⟨12837,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12837,by decide⟩ = (⟨779,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12837,by decide⟩ = (⟨510550111,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12837_0_0j0
  · exact n12837_0_0j1
  · exact n12837_0_0j2
  · exact n12837_0_0j3
  · exact n12837_0_0j4
  · exact n12837_0_0j5
  · exact n12837_0_0j6
  · exact n12837_0_0j7
  · exact n12837_0_0j8
  · exact n12837_0_0j9
  · exact n12837_0_0j10
private theorem n12838_0_0j0 : SpanFeatureComponent (atomOwner ⟨12838,by decide⟩) 144 (⟨510550111,707788800,by decide,by decide⟩ : ℚ) (⟨2363773,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12838_0_0v (by simp) n12838_0_0t0
private theorem n12838_0_0j1 : SpanFeatureComponent (atomOwner ⟨12838,by decide⟩) 144 (⟨510550111,707788800,by decide,by decide⟩ : ℚ) (⟨2363773,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12838_0_0v (by simp) n12838_0_0t1
private theorem n12838_0_0j2 : SpanFeatureComponent (atomOwner ⟨12838,by decide⟩) 144 (⟨510550111,707788800,by decide,by decide⟩ : ℚ) (⟨2363773,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12838_0_0v (by simp) n12838_0_0t2
private theorem n12838_0_0j3 : SpanFeatureComponent (atomOwner ⟨12838,by decide⟩) 144 (⟨510550111,707788800,by decide,by decide⟩ : ℚ) (⟨2363773,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12838_0_0v (by simp) n12838_0_0t3
private theorem n12838_0_0j5 : SpanFeatureComponent (atomOwner ⟨12838,by decide⟩) 144 (⟨510550111,707788800,by decide,by decide⟩ : ℚ) (⟨2363773,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12838_0_0v (by simp) n12838_0_0t5
private theorem n12838_0_0j6 : SpanFeatureComponent (atomOwner ⟨12838,by decide⟩) 144 (⟨510550111,707788800,by decide,by decide⟩ : ℚ) (⟨2363773,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12838_0_0v (fun _ => activeSpan144) n12838_0_0t6
private theorem n12838_0_0j7 : SpanFeatureComponent (atomOwner ⟨12838,by decide⟩) 144 (⟨510550111,707788800,by decide,by decide⟩ : ℚ) (⟨2363773,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12838_0_0v (by simp) n12838_0_0t7
private theorem n12838_0_0j8 : SpanFeatureComponent (atomOwner ⟨12838,by decide⟩) 144 (⟨510550111,707788800,by decide,by decide⟩ : ℚ) (⟨2363773,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12838_0_0v (by simp) n12838_0_0t8
private theorem n12838_0_0j9 : SpanFeatureComponent (atomOwner ⟨12838,by decide⟩) 144 (⟨510550111,707788800,by decide,by decide⟩ : ℚ) (⟨2363773,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12838_0_0v (by simp) n12838_0_0t9
private theorem n12838_0_0j4 : SpanFeatureComponent (atomOwner ⟨12838,by decide⟩) 144 (⟨510550111,707788800,by decide,by decide⟩ : ℚ) (⟨2363773,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12838_valid endpointValue12839_valid endpointPass12838_4
private theorem n12838_0_0j10 : SpanFeatureComponent (atomOwner ⟨12838,by decide⟩) 144 (⟨510550111,707788800,by decide,by decide⟩ : ℚ) (⟨2363773,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12838_valid endpointValue12839_valid endpointPass12838_10
theorem atomReplay12838 : Numerics.SpanFeatureBounds (atomOwner ⟨12838,by decide⟩) (atomSpan ⟨12838,by decide⟩) (atomLeft ⟨12838,by decide⟩) (atomRight ⟨12838,by decide⟩) := by
  have hs : atomSpan ⟨12838,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12838,by decide⟩ = (⟨510550111,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12838,by decide⟩ = (⟨2363773,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12838_0_0j0
  · exact n12838_0_0j1
  · exact n12838_0_0j2
  · exact n12838_0_0j3
  · exact n12838_0_0j4
  · exact n12838_0_0j5
  · exact n12838_0_0j6
  · exact n12838_0_0j7
  · exact n12838_0_0j8
  · exact n12838_0_0j9
  · exact n12838_0_0j10
private theorem n12839_0_0j0 : SpanFeatureComponent (atomOwner ⟨12839,by decide⟩) 144 (⟨2363773,3276800,by decide,by decide⟩ : ℚ) (⟨102120001,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12839_0_0v (by simp) n12839_0_0t0
private theorem n12839_0_0j1 : SpanFeatureComponent (atomOwner ⟨12839,by decide⟩) 144 (⟨2363773,3276800,by decide,by decide⟩ : ℚ) (⟨102120001,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12839_0_0v (by simp) n12839_0_0t1
private theorem n12839_0_0j2 : SpanFeatureComponent (atomOwner ⟨12839,by decide⟩) 144 (⟨2363773,3276800,by decide,by decide⟩ : ℚ) (⟨102120001,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12839_0_0v (by simp) n12839_0_0t2
private theorem n12839_0_0j3 : SpanFeatureComponent (atomOwner ⟨12839,by decide⟩) 144 (⟨2363773,3276800,by decide,by decide⟩ : ℚ) (⟨102120001,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12839_0_0v (by simp) n12839_0_0t3
private theorem n12839_0_0j5 : SpanFeatureComponent (atomOwner ⟨12839,by decide⟩) 144 (⟨2363773,3276800,by decide,by decide⟩ : ℚ) (⟨102120001,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12839_0_0v (by simp) n12839_0_0t5
private theorem n12839_0_0j6 : SpanFeatureComponent (atomOwner ⟨12839,by decide⟩) 144 (⟨2363773,3276800,by decide,by decide⟩ : ℚ) (⟨102120001,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12839_0_0v (fun _ => activeSpan144) n12839_0_0t6
private theorem n12839_0_0j7 : SpanFeatureComponent (atomOwner ⟨12839,by decide⟩) 144 (⟨2363773,3276800,by decide,by decide⟩ : ℚ) (⟨102120001,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12839_0_0v (by simp) n12839_0_0t7
private theorem n12839_0_0j8 : SpanFeatureComponent (atomOwner ⟨12839,by decide⟩) 144 (⟨2363773,3276800,by decide,by decide⟩ : ℚ) (⟨102120001,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12839_0_0v (by simp) n12839_0_0t8
private theorem n12839_0_0j9 : SpanFeatureComponent (atomOwner ⟨12839,by decide⟩) 144 (⟨2363773,3276800,by decide,by decide⟩ : ℚ) (⟨102120001,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12839_0_0v (by simp) n12839_0_0t9
private theorem n12839_0_0j4 : SpanFeatureComponent (atomOwner ⟨12839,by decide⟩) 144 (⟨2363773,3276800,by decide,by decide⟩ : ℚ) (⟨102120001,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12839_valid endpointValue12840_valid endpointPass12839_4
private theorem n12839_0_0j10 : SpanFeatureComponent (atomOwner ⟨12839,by decide⟩) 144 (⟨2363773,3276800,by decide,by decide⟩ : ℚ) (⟨102120001,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12839_valid endpointValue12840_valid endpointPass12839_10
theorem atomReplay12839 : Numerics.SpanFeatureBounds (atomOwner ⟨12839,by decide⟩) (atomSpan ⟨12839,by decide⟩) (atomLeft ⟨12839,by decide⟩) (atomRight ⟨12839,by decide⟩) := by
  have hs : atomSpan ⟨12839,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12839,by decide⟩ = (⟨2363773,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12839,by decide⟩ = (⟨102120001,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12839_0_0j0
  · exact n12839_0_0j1
  · exact n12839_0_0j2
  · exact n12839_0_0j3
  · exact n12839_0_0j4
  · exact n12839_0_0j5
  · exact n12839_0_0j6
  · exact n12839_0_0j7
  · exact n12839_0_0j8
  · exact n12839_0_0j9
  · exact n12839_0_0j10
private theorem n12840_0_0j0 : SpanFeatureComponent (atomOwner ⟨12840,by decide⟩) 144 (⟨102120001,141557760,by decide,by decide⟩ : ℚ) (⟨7978519,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12840_0_0v (by simp) n12840_0_0t0
private theorem n12840_0_0j1 : SpanFeatureComponent (atomOwner ⟨12840,by decide⟩) 144 (⟨102120001,141557760,by decide,by decide⟩ : ℚ) (⟨7978519,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12840_0_0v (by simp) n12840_0_0t1
private theorem n12840_0_0j2 : SpanFeatureComponent (atomOwner ⟨12840,by decide⟩) 144 (⟨102120001,141557760,by decide,by decide⟩ : ℚ) (⟨7978519,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12840_0_0v (by simp) n12840_0_0t2
private theorem n12840_0_0j3 : SpanFeatureComponent (atomOwner ⟨12840,by decide⟩) 144 (⟨102120001,141557760,by decide,by decide⟩ : ℚ) (⟨7978519,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12840_0_0v (by simp) n12840_0_0t3
private theorem n12840_0_0j5 : SpanFeatureComponent (atomOwner ⟨12840,by decide⟩) 144 (⟨102120001,141557760,by decide,by decide⟩ : ℚ) (⟨7978519,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12840_0_0v (by simp) n12840_0_0t5
private theorem n12840_0_0j6 : SpanFeatureComponent (atomOwner ⟨12840,by decide⟩) 144 (⟨102120001,141557760,by decide,by decide⟩ : ℚ) (⟨7978519,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12840_0_0v (fun _ => activeSpan144) n12840_0_0t6
private theorem n12840_0_0j7 : SpanFeatureComponent (atomOwner ⟨12840,by decide⟩) 144 (⟨102120001,141557760,by decide,by decide⟩ : ℚ) (⟨7978519,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12840_0_0v (by simp) n12840_0_0t7
private theorem n12840_0_0j8 : SpanFeatureComponent (atomOwner ⟨12840,by decide⟩) 144 (⟨102120001,141557760,by decide,by decide⟩ : ℚ) (⟨7978519,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12840_0_0v (by simp) n12840_0_0t8
private theorem n12840_0_0j9 : SpanFeatureComponent (atomOwner ⟨12840,by decide⟩) 144 (⟨102120001,141557760,by decide,by decide⟩ : ℚ) (⟨7978519,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12840_0_0v (by simp) n12840_0_0t9
private theorem n12840_0_0j4 : SpanFeatureComponent (atomOwner ⟨12840,by decide⟩) 144 (⟨102120001,141557760,by decide,by decide⟩ : ℚ) (⟨7978519,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12840_valid endpointValue12841_valid endpointPass12840_4
private theorem n12840_0_0j10 : SpanFeatureComponent (atomOwner ⟨12840,by decide⟩) 144 (⟨102120001,141557760,by decide,by decide⟩ : ℚ) (⟨7978519,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12840_valid endpointValue12841_valid endpointPass12840_10
theorem atomReplay12840 : Numerics.SpanFeatureBounds (atomOwner ⟨12840,by decide⟩) (atomSpan ⟨12840,by decide⟩) (atomLeft ⟨12840,by decide⟩) (atomRight ⟨12840,by decide⟩) := by
  have hs : atomSpan ⟨12840,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12840,by decide⟩ = (⟨102120001,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12840,by decide⟩ = (⟨7978519,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12840_0_0j0
  · exact n12840_0_0j1
  · exact n12840_0_0j2
  · exact n12840_0_0j3
  · exact n12840_0_0j4
  · exact n12840_0_0j5
  · exact n12840_0_0j6
  · exact n12840_0_0j7
  · exact n12840_0_0j8
  · exact n12840_0_0j9
  · exact n12840_0_0j10
private theorem n12841_0_0j0 : SpanFeatureComponent (atomOwner ⟨12841,by decide⟩) 144 (⟨7978519,11059200,by decide,by decide⟩ : ℚ) (⟨3782597,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12841_0_0v (by simp) n12841_0_0t0
private theorem n12841_0_0j1 : SpanFeatureComponent (atomOwner ⟨12841,by decide⟩) 144 (⟨7978519,11059200,by decide,by decide⟩ : ℚ) (⟨3782597,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12841_0_0v (by simp) n12841_0_0t1
private theorem n12841_0_0j2 : SpanFeatureComponent (atomOwner ⟨12841,by decide⟩) 144 (⟨7978519,11059200,by decide,by decide⟩ : ℚ) (⟨3782597,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12841_0_0v (by simp) n12841_0_0t2
private theorem n12841_0_0j3 : SpanFeatureComponent (atomOwner ⟨12841,by decide⟩) 144 (⟨7978519,11059200,by decide,by decide⟩ : ℚ) (⟨3782597,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12841_0_0v (by simp) n12841_0_0t3
private theorem n12841_0_0j5 : SpanFeatureComponent (atomOwner ⟨12841,by decide⟩) 144 (⟨7978519,11059200,by decide,by decide⟩ : ℚ) (⟨3782597,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12841_0_0v (by simp) n12841_0_0t5
private theorem n12841_0_0j6 : SpanFeatureComponent (atomOwner ⟨12841,by decide⟩) 144 (⟨7978519,11059200,by decide,by decide⟩ : ℚ) (⟨3782597,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12841_0_0v (fun _ => activeSpan144) n12841_0_0t6
private theorem n12841_0_0j7 : SpanFeatureComponent (atomOwner ⟨12841,by decide⟩) 144 (⟨7978519,11059200,by decide,by decide⟩ : ℚ) (⟨3782597,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12841_0_0v (by simp) n12841_0_0t7
private theorem n12841_0_0j8 : SpanFeatureComponent (atomOwner ⟨12841,by decide⟩) 144 (⟨7978519,11059200,by decide,by decide⟩ : ℚ) (⟨3782597,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12841_0_0v (by simp) n12841_0_0t8
private theorem n12841_0_0j9 : SpanFeatureComponent (atomOwner ⟨12841,by decide⟩) 144 (⟨7978519,11059200,by decide,by decide⟩ : ℚ) (⟨3782597,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12841_0_0v (by simp) n12841_0_0t9
private theorem n12841_0_0j4 : SpanFeatureComponent (atomOwner ⟨12841,by decide⟩) 144 (⟨7978519,11059200,by decide,by decide⟩ : ℚ) (⟨3782597,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12841_valid endpointValue12842_valid endpointPass12841_4
private theorem n12841_0_0j10 : SpanFeatureComponent (atomOwner ⟨12841,by decide⟩) 144 (⟨7978519,11059200,by decide,by decide⟩ : ℚ) (⟨3782597,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12841_valid endpointValue12842_valid endpointPass12841_10
theorem atomReplay12841 : Numerics.SpanFeatureBounds (atomOwner ⟨12841,by decide⟩) (atomSpan ⟨12841,by decide⟩) (atomLeft ⟨12841,by decide⟩) (atomRight ⟨12841,by decide⟩) := by
  have hs : atomSpan ⟨12841,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12841,by decide⟩ = (⟨7978519,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12841,by decide⟩ = (⟨3782597,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12841_0_0j0
  · exact n12841_0_0j1
  · exact n12841_0_0j2
  · exact n12841_0_0j3
  · exact n12841_0_0j4
  · exact n12841_0_0j5
  · exact n12841_0_0j6
  · exact n12841_0_0j7
  · exact n12841_0_0j8
  · exact n12841_0_0j9
  · exact n12841_0_0j10
private theorem n12842_0_0j0 : SpanFeatureComponent (atomOwner ⟨12842,by decide⟩) 144 (⟨3782597,5242880,by decide,by decide⟩ : ℚ) (⟨63834517,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12842_0_0v (by simp) n12842_0_0t0
private theorem n12842_0_0j1 : SpanFeatureComponent (atomOwner ⟨12842,by decide⟩) 144 (⟨3782597,5242880,by decide,by decide⟩ : ℚ) (⟨63834517,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12842_0_0v (by simp) n12842_0_0t1
private theorem n12842_0_0j2 : SpanFeatureComponent (atomOwner ⟨12842,by decide⟩) 144 (⟨3782597,5242880,by decide,by decide⟩ : ℚ) (⟨63834517,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12842_0_0v (by simp) n12842_0_0t2
private theorem n12842_0_0j3 : SpanFeatureComponent (atomOwner ⟨12842,by decide⟩) 144 (⟨3782597,5242880,by decide,by decide⟩ : ℚ) (⟨63834517,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12842_0_0v (by simp) n12842_0_0t3
private theorem n12842_0_0j5 : SpanFeatureComponent (atomOwner ⟨12842,by decide⟩) 144 (⟨3782597,5242880,by decide,by decide⟩ : ℚ) (⟨63834517,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12842_0_0v (by simp) n12842_0_0t5
private theorem n12842_0_0j6 : SpanFeatureComponent (atomOwner ⟨12842,by decide⟩) 144 (⟨3782597,5242880,by decide,by decide⟩ : ℚ) (⟨63834517,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12842_0_0v (fun _ => activeSpan144) n12842_0_0t6
private theorem n12842_0_0j7 : SpanFeatureComponent (atomOwner ⟨12842,by decide⟩) 144 (⟨3782597,5242880,by decide,by decide⟩ : ℚ) (⟨63834517,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12842_0_0v (by simp) n12842_0_0t7
private theorem n12842_0_0j8 : SpanFeatureComponent (atomOwner ⟨12842,by decide⟩) 144 (⟨3782597,5242880,by decide,by decide⟩ : ℚ) (⟨63834517,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12842_0_0v (by simp) n12842_0_0t8
private theorem n12842_0_0j9 : SpanFeatureComponent (atomOwner ⟨12842,by decide⟩) 144 (⟨3782597,5242880,by decide,by decide⟩ : ℚ) (⟨63834517,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12842_0_0v (by simp) n12842_0_0t9
private theorem n12842_0_0j4 : SpanFeatureComponent (atomOwner ⟨12842,by decide⟩) 144 (⟨3782597,5242880,by decide,by decide⟩ : ℚ) (⟨63834517,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12842_valid endpointValue12843_valid endpointPass12842_4
private theorem n12842_0_0j10 : SpanFeatureComponent (atomOwner ⟨12842,by decide⟩) 144 (⟨3782597,5242880,by decide,by decide⟩ : ℚ) (⟨63834517,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12842_valid endpointValue12843_valid endpointPass12842_10
theorem atomReplay12842 : Numerics.SpanFeatureBounds (atomOwner ⟨12842,by decide⟩) (atomSpan ⟨12842,by decide⟩) (atomLeft ⟨12842,by decide⟩) (atomRight ⟨12842,by decide⟩) := by
  have hs : atomSpan ⟨12842,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12842,by decide⟩ = (⟨3782597,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12842,by decide⟩ = (⟨63834517,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12842_0_0j0
  · exact n12842_0_0j1
  · exact n12842_0_0j2
  · exact n12842_0_0j3
  · exact n12842_0_0j4
  · exact n12842_0_0j5
  · exact n12842_0_0j6
  · exact n12842_0_0j7
  · exact n12842_0_0j8
  · exact n12842_0_0j9
  · exact n12842_0_0j10
private theorem n12843_0_0j0 : SpanFeatureComponent (atomOwner ⟨12843,by decide⟩) 144 (⟨63834517,88473600,by decide,by decide⟩ : ℚ) (⟨510701833,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12843_0_0v (by simp) n12843_0_0t0
private theorem n12843_0_0j1 : SpanFeatureComponent (atomOwner ⟨12843,by decide⟩) 144 (⟨63834517,88473600,by decide,by decide⟩ : ℚ) (⟨510701833,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12843_0_0v (by simp) n12843_0_0t1
private theorem n12843_0_0j2 : SpanFeatureComponent (atomOwner ⟨12843,by decide⟩) 144 (⟨63834517,88473600,by decide,by decide⟩ : ℚ) (⟨510701833,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12843_0_0v (by simp) n12843_0_0t2
private theorem n12843_0_0j3 : SpanFeatureComponent (atomOwner ⟨12843,by decide⟩) 144 (⟨63834517,88473600,by decide,by decide⟩ : ℚ) (⟨510701833,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12843_0_0v (by simp) n12843_0_0t3
private theorem n12843_0_0j5 : SpanFeatureComponent (atomOwner ⟨12843,by decide⟩) 144 (⟨63834517,88473600,by decide,by decide⟩ : ℚ) (⟨510701833,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12843_0_0v (by simp) n12843_0_0t5
private theorem n12843_0_0j6 : SpanFeatureComponent (atomOwner ⟨12843,by decide⟩) 144 (⟨63834517,88473600,by decide,by decide⟩ : ℚ) (⟨510701833,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12843_0_0v (fun _ => activeSpan144) n12843_0_0t6
private theorem n12843_0_0j7 : SpanFeatureComponent (atomOwner ⟨12843,by decide⟩) 144 (⟨63834517,88473600,by decide,by decide⟩ : ℚ) (⟨510701833,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12843_0_0v (by simp) n12843_0_0t7
private theorem n12843_0_0j8 : SpanFeatureComponent (atomOwner ⟨12843,by decide⟩) 144 (⟨63834517,88473600,by decide,by decide⟩ : ℚ) (⟨510701833,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12843_0_0v (by simp) n12843_0_0t8
private theorem n12843_0_0j9 : SpanFeatureComponent (atomOwner ⟨12843,by decide⟩) 144 (⟨63834517,88473600,by decide,by decide⟩ : ℚ) (⟨510701833,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12843_0_0v (by simp) n12843_0_0t9
private theorem n12843_0_0j4 : SpanFeatureComponent (atomOwner ⟨12843,by decide⟩) 144 (⟨63834517,88473600,by decide,by decide⟩ : ℚ) (⟨510701833,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12843_valid endpointValue12844_valid endpointPass12843_4
private theorem n12843_0_0j10 : SpanFeatureComponent (atomOwner ⟨12843,by decide⟩) 144 (⟨63834517,88473600,by decide,by decide⟩ : ℚ) (⟨510701833,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12843_valid endpointValue12844_valid endpointPass12843_10
theorem atomReplay12843 : Numerics.SpanFeatureBounds (atomOwner ⟨12843,by decide⟩) (atomSpan ⟨12843,by decide⟩) (atomLeft ⟨12843,by decide⟩) (atomRight ⟨12843,by decide⟩) := by
  have hs : atomSpan ⟨12843,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12843,by decide⟩ = (⟨63834517,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12843,by decide⟩ = (⟨510701833,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12843_0_0j0
  · exact n12843_0_0j1
  · exact n12843_0_0j2
  · exact n12843_0_0j3
  · exact n12843_0_0j4
  · exact n12843_0_0j5
  · exact n12843_0_0j6
  · exact n12843_0_0j7
  · exact n12843_0_0j8
  · exact n12843_0_0j9
  · exact n12843_0_0j10
private theorem n12844_0_0j0 : SpanFeatureComponent (atomOwner ⟨12844,by decide⟩) 144 (⟨510701833,707788800,by decide,by decide⟩ : ℚ) (⟨7389,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12844_0_0v (by simp) n12844_0_0t0
private theorem n12844_0_0j1 : SpanFeatureComponent (atomOwner ⟨12844,by decide⟩) 144 (⟨510701833,707788800,by decide,by decide⟩ : ℚ) (⟨7389,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12844_0_0v (by simp) n12844_0_0t1
private theorem n12844_0_0j2 : SpanFeatureComponent (atomOwner ⟨12844,by decide⟩) 144 (⟨510701833,707788800,by decide,by decide⟩ : ℚ) (⟨7389,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12844_0_0v (by simp) n12844_0_0t2
private theorem n12844_0_0j3 : SpanFeatureComponent (atomOwner ⟨12844,by decide⟩) 144 (⟨510701833,707788800,by decide,by decide⟩ : ℚ) (⟨7389,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12844_0_0v (by simp) n12844_0_0t3
private theorem n12844_0_0j5 : SpanFeatureComponent (atomOwner ⟨12844,by decide⟩) 144 (⟨510701833,707788800,by decide,by decide⟩ : ℚ) (⟨7389,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12844_0_0v (by simp) n12844_0_0t5
private theorem n12844_0_0j6 : SpanFeatureComponent (atomOwner ⟨12844,by decide⟩) 144 (⟨510701833,707788800,by decide,by decide⟩ : ℚ) (⟨7389,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12844_0_0v (fun _ => activeSpan144) n12844_0_0t6
private theorem n12844_0_0j7 : SpanFeatureComponent (atomOwner ⟨12844,by decide⟩) 144 (⟨510701833,707788800,by decide,by decide⟩ : ℚ) (⟨7389,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12844_0_0v (by simp) n12844_0_0t7
private theorem n12844_0_0j8 : SpanFeatureComponent (atomOwner ⟨12844,by decide⟩) 144 (⟨510701833,707788800,by decide,by decide⟩ : ℚ) (⟨7389,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12844_0_0v (by simp) n12844_0_0t8
private theorem n12844_0_0j9 : SpanFeatureComponent (atomOwner ⟨12844,by decide⟩) 144 (⟨510701833,707788800,by decide,by decide⟩ : ℚ) (⟨7389,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12844_0_0v (by simp) n12844_0_0t9
private theorem n12844_0_0j4 : SpanFeatureComponent (atomOwner ⟨12844,by decide⟩) 144 (⟨510701833,707788800,by decide,by decide⟩ : ℚ) (⟨7389,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12844_valid endpointValue12845_valid endpointPass12844_4
private theorem n12844_0_0j10 : SpanFeatureComponent (atomOwner ⟨12844,by decide⟩) 144 (⟨510701833,707788800,by decide,by decide⟩ : ℚ) (⟨7389,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12844_valid endpointValue12845_valid endpointPass12844_10
theorem atomReplay12844 : Numerics.SpanFeatureBounds (atomOwner ⟨12844,by decide⟩) (atomSpan ⟨12844,by decide⟩) (atomLeft ⟨12844,by decide⟩) (atomRight ⟨12844,by decide⟩) := by
  have hs : atomSpan ⟨12844,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12844,by decide⟩ = (⟨510701833,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12844,by decide⟩ = (⟨7389,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12844_0_0j0
  · exact n12844_0_0j1
  · exact n12844_0_0j2
  · exact n12844_0_0j3
  · exact n12844_0_0j4
  · exact n12844_0_0j5
  · exact n12844_0_0j6
  · exact n12844_0_0j7
  · exact n12844_0_0j8
  · exact n12844_0_0j9
  · exact n12844_0_0j10
private theorem n12845_0_0j0 : SpanFeatureComponent (atomOwner ⟨12845,by decide⟩) 144 (⟨7389,10240,by decide,by decide⟩ : ℚ) (⟨510753671,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12845_0_0v (by simp) n12845_0_0t0
private theorem n12845_0_0j1 : SpanFeatureComponent (atomOwner ⟨12845,by decide⟩) 144 (⟨7389,10240,by decide,by decide⟩ : ℚ) (⟨510753671,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12845_0_0v (by simp) n12845_0_0t1
private theorem n12845_0_0j2 : SpanFeatureComponent (atomOwner ⟨12845,by decide⟩) 144 (⟨7389,10240,by decide,by decide⟩ : ℚ) (⟨510753671,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12845_0_0v (by simp) n12845_0_0t2
private theorem n12845_0_0j3 : SpanFeatureComponent (atomOwner ⟨12845,by decide⟩) 144 (⟨7389,10240,by decide,by decide⟩ : ℚ) (⟨510753671,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12845_0_0v (by simp) n12845_0_0t3
private theorem n12845_0_0j5 : SpanFeatureComponent (atomOwner ⟨12845,by decide⟩) 144 (⟨7389,10240,by decide,by decide⟩ : ℚ) (⟨510753671,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12845_0_0v (by simp) n12845_0_0t5
private theorem n12845_0_0j6 : SpanFeatureComponent (atomOwner ⟨12845,by decide⟩) 144 (⟨7389,10240,by decide,by decide⟩ : ℚ) (⟨510753671,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12845_0_0v (fun _ => activeSpan144) n12845_0_0t6
private theorem n12845_0_0j7 : SpanFeatureComponent (atomOwner ⟨12845,by decide⟩) 144 (⟨7389,10240,by decide,by decide⟩ : ℚ) (⟨510753671,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12845_0_0v (by simp) n12845_0_0t7
private theorem n12845_0_0j8 : SpanFeatureComponent (atomOwner ⟨12845,by decide⟩) 144 (⟨7389,10240,by decide,by decide⟩ : ℚ) (⟨510753671,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12845_0_0v (by simp) n12845_0_0t8
private theorem n12845_0_0j9 : SpanFeatureComponent (atomOwner ⟨12845,by decide⟩) 144 (⟨7389,10240,by decide,by decide⟩ : ℚ) (⟨510753671,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12845_0_0v (by simp) n12845_0_0t9
private theorem n12845_0_0j4 : SpanFeatureComponent (atomOwner ⟨12845,by decide⟩) 144 (⟨7389,10240,by decide,by decide⟩ : ℚ) (⟨510753671,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12845_valid endpointValue12846_valid endpointPass12845_4
private theorem n12845_0_0j10 : SpanFeatureComponent (atomOwner ⟨12845,by decide⟩) 144 (⟨7389,10240,by decide,by decide⟩ : ℚ) (⟨510753671,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12845_valid endpointValue12846_valid endpointPass12845_10
theorem atomReplay12845 : Numerics.SpanFeatureBounds (atomOwner ⟨12845,by decide⟩) (atomSpan ⟨12845,by decide⟩) (atomLeft ⟨12845,by decide⟩) (atomRight ⟨12845,by decide⟩) := by
  have hs : atomSpan ⟨12845,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12845,by decide⟩ = (⟨7389,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12845,by decide⟩ = (⟨510753671,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12845_0_0j0
  · exact n12845_0_0j1
  · exact n12845_0_0j2
  · exact n12845_0_0j3
  · exact n12845_0_0j4
  · exact n12845_0_0j5
  · exact n12845_0_0j6
  · exact n12845_0_0j7
  · exact n12845_0_0j8
  · exact n12845_0_0j9
  · exact n12845_0_0j10
private theorem n12846_0_0j0 : SpanFeatureComponent (atomOwner ⟨12846,by decide⟩) 144 (⟨510753671,707788800,by decide,by decide⟩ : ℚ) (⟨2553899,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12846_0_0v (by simp) n12846_0_0t0
private theorem n12846_0_0j1 : SpanFeatureComponent (atomOwner ⟨12846,by decide⟩) 144 (⟨510753671,707788800,by decide,by decide⟩ : ℚ) (⟨2553899,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12846_0_0v (by simp) n12846_0_0t1
private theorem n12846_0_0j2 : SpanFeatureComponent (atomOwner ⟨12846,by decide⟩) 144 (⟨510753671,707788800,by decide,by decide⟩ : ℚ) (⟨2553899,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12846_0_0v (by simp) n12846_0_0t2
private theorem n12846_0_0j3 : SpanFeatureComponent (atomOwner ⟨12846,by decide⟩) 144 (⟨510753671,707788800,by decide,by decide⟩ : ℚ) (⟨2553899,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12846_0_0v (by simp) n12846_0_0t3
private theorem n12846_0_0j5 : SpanFeatureComponent (atomOwner ⟨12846,by decide⟩) 144 (⟨510753671,707788800,by decide,by decide⟩ : ℚ) (⟨2553899,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12846_0_0v (by simp) n12846_0_0t5
private theorem n12846_0_0j6 : SpanFeatureComponent (atomOwner ⟨12846,by decide⟩) 144 (⟨510753671,707788800,by decide,by decide⟩ : ℚ) (⟨2553899,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12846_0_0v (fun _ => activeSpan144) n12846_0_0t6
private theorem n12846_0_0j7 : SpanFeatureComponent (atomOwner ⟨12846,by decide⟩) 144 (⟨510753671,707788800,by decide,by decide⟩ : ℚ) (⟨2553899,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12846_0_0v (by simp) n12846_0_0t7
private theorem n12846_0_0j8 : SpanFeatureComponent (atomOwner ⟨12846,by decide⟩) 144 (⟨510753671,707788800,by decide,by decide⟩ : ℚ) (⟨2553899,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12846_0_0v (by simp) n12846_0_0t8
private theorem n12846_0_0j9 : SpanFeatureComponent (atomOwner ⟨12846,by decide⟩) 144 (⟨510753671,707788800,by decide,by decide⟩ : ℚ) (⟨2553899,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12846_0_0v (by simp) n12846_0_0t9
private theorem n12846_0_0j4 : SpanFeatureComponent (atomOwner ⟨12846,by decide⟩) 144 (⟨510753671,707788800,by decide,by decide⟩ : ℚ) (⟨2553899,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12846_valid endpointValue12847_valid endpointPass12846_4
private theorem n12846_0_0j10 : SpanFeatureComponent (atomOwner ⟨12846,by decide⟩) 144 (⟨510753671,707788800,by decide,by decide⟩ : ℚ) (⟨2553899,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12846_valid endpointValue12847_valid endpointPass12846_10
theorem atomReplay12846 : Numerics.SpanFeatureBounds (atomOwner ⟨12846,by decide⟩) (atomSpan ⟨12846,by decide⟩) (atomLeft ⟨12846,by decide⟩) (atomRight ⟨12846,by decide⟩) := by
  have hs : atomSpan ⟨12846,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12846,by decide⟩ = (⟨510753671,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12846,by decide⟩ = (⟨2553899,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12846_0_0j0
  · exact n12846_0_0j1
  · exact n12846_0_0j2
  · exact n12846_0_0j3
  · exact n12846_0_0j4
  · exact n12846_0_0j5
  · exact n12846_0_0j6
  · exact n12846_0_0j7
  · exact n12846_0_0j8
  · exact n12846_0_0j9
  · exact n12846_0_0j10
private theorem n12847_0_0j0 : SpanFeatureComponent (atomOwner ⟨12847,by decide⟩) 144 (⟨2553899,3538944,by decide,by decide⟩ : ℚ) (⟨18918743,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12847_0_0v (by simp) n12847_0_0t0
private theorem n12847_0_0j1 : SpanFeatureComponent (atomOwner ⟨12847,by decide⟩) 144 (⟨2553899,3538944,by decide,by decide⟩ : ℚ) (⟨18918743,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12847_0_0v (by simp) n12847_0_0t1
private theorem n12847_0_0j2 : SpanFeatureComponent (atomOwner ⟨12847,by decide⟩) 144 (⟨2553899,3538944,by decide,by decide⟩ : ℚ) (⟨18918743,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12847_0_0v (by simp) n12847_0_0t2
private theorem n12847_0_0j3 : SpanFeatureComponent (atomOwner ⟨12847,by decide⟩) 144 (⟨2553899,3538944,by decide,by decide⟩ : ℚ) (⟨18918743,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12847_0_0v (by simp) n12847_0_0t3
private theorem n12847_0_0j5 : SpanFeatureComponent (atomOwner ⟨12847,by decide⟩) 144 (⟨2553899,3538944,by decide,by decide⟩ : ℚ) (⟨18918743,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12847_0_0v (by simp) n12847_0_0t5
private theorem n12847_0_0j6 : SpanFeatureComponent (atomOwner ⟨12847,by decide⟩) 144 (⟨2553899,3538944,by decide,by decide⟩ : ℚ) (⟨18918743,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12847_0_0v (fun _ => activeSpan144) n12847_0_0t6
private theorem n12847_0_0j7 : SpanFeatureComponent (atomOwner ⟨12847,by decide⟩) 144 (⟨2553899,3538944,by decide,by decide⟩ : ℚ) (⟨18918743,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12847_0_0v (by simp) n12847_0_0t7
private theorem n12847_0_0j8 : SpanFeatureComponent (atomOwner ⟨12847,by decide⟩) 144 (⟨2553899,3538944,by decide,by decide⟩ : ℚ) (⟨18918743,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12847_0_0v (by simp) n12847_0_0t8
private theorem n12847_0_0j9 : SpanFeatureComponent (atomOwner ⟨12847,by decide⟩) 144 (⟨2553899,3538944,by decide,by decide⟩ : ℚ) (⟨18918743,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12847_0_0v (by simp) n12847_0_0t9
private theorem n12847_0_0j4 : SpanFeatureComponent (atomOwner ⟨12847,by decide⟩) 144 (⟨2553899,3538944,by decide,by decide⟩ : ℚ) (⟨18918743,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12847_valid endpointValue12848_valid endpointPass12847_4
private theorem n12847_0_0j10 : SpanFeatureComponent (atomOwner ⟨12847,by decide⟩) 144 (⟨2553899,3538944,by decide,by decide⟩ : ℚ) (⟨18918743,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12847_valid endpointValue12848_valid endpointPass12847_10
theorem atomReplay12847 : Numerics.SpanFeatureBounds (atomOwner ⟨12847,by decide⟩) (atomSpan ⟨12847,by decide⟩) (atomLeft ⟨12847,by decide⟩) (atomRight ⟨12847,by decide⟩) := by
  have hs : atomSpan ⟨12847,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12847,by decide⟩ = (⟨2553899,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12847,by decide⟩ = (⟨18918743,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12847_0_0j0
  · exact n12847_0_0j1
  · exact n12847_0_0j2
  · exact n12847_0_0j3
  · exact n12847_0_0j4
  · exact n12847_0_0j5
  · exact n12847_0_0j6
  · exact n12847_0_0j7
  · exact n12847_0_0j8
  · exact n12847_0_0j9
  · exact n12847_0_0j10
private theorem n12848_0_0j0 : SpanFeatureComponent (atomOwner ⟨12848,by decide⟩) 144 (⟨18918743,26214400,by decide,by decide⟩ : ℚ) (⟨7981757,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12848_0_0v (by simp) n12848_0_0t0
private theorem n12848_0_0j1 : SpanFeatureComponent (atomOwner ⟨12848,by decide⟩) 144 (⟨18918743,26214400,by decide,by decide⟩ : ℚ) (⟨7981757,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12848_0_0v (by simp) n12848_0_0t1
private theorem n12848_0_0j2 : SpanFeatureComponent (atomOwner ⟨12848,by decide⟩) 144 (⟨18918743,26214400,by decide,by decide⟩ : ℚ) (⟨7981757,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12848_0_0v (by simp) n12848_0_0t2
private theorem n12848_0_0j3 : SpanFeatureComponent (atomOwner ⟨12848,by decide⟩) 144 (⟨18918743,26214400,by decide,by decide⟩ : ℚ) (⟨7981757,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12848_0_0v (by simp) n12848_0_0t3
private theorem n12848_0_0j5 : SpanFeatureComponent (atomOwner ⟨12848,by decide⟩) 144 (⟨18918743,26214400,by decide,by decide⟩ : ℚ) (⟨7981757,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12848_0_0v (by simp) n12848_0_0t5
private theorem n12848_0_0j6 : SpanFeatureComponent (atomOwner ⟨12848,by decide⟩) 144 (⟨18918743,26214400,by decide,by decide⟩ : ℚ) (⟨7981757,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12848_0_0v (fun _ => activeSpan144) n12848_0_0t6
private theorem n12848_0_0j7 : SpanFeatureComponent (atomOwner ⟨12848,by decide⟩) 144 (⟨18918743,26214400,by decide,by decide⟩ : ℚ) (⟨7981757,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12848_0_0v (by simp) n12848_0_0t7
private theorem n12848_0_0j8 : SpanFeatureComponent (atomOwner ⟨12848,by decide⟩) 144 (⟨18918743,26214400,by decide,by decide⟩ : ℚ) (⟨7981757,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12848_0_0v (by simp) n12848_0_0t8
private theorem n12848_0_0j9 : SpanFeatureComponent (atomOwner ⟨12848,by decide⟩) 144 (⟨18918743,26214400,by decide,by decide⟩ : ℚ) (⟨7981757,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12848_0_0v (by simp) n12848_0_0t9
private theorem n12848_0_0j4 : SpanFeatureComponent (atomOwner ⟨12848,by decide⟩) 144 (⟨18918743,26214400,by decide,by decide⟩ : ℚ) (⟨7981757,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12848_valid endpointValue12849_valid endpointPass12848_4
private theorem n12848_0_0j10 : SpanFeatureComponent (atomOwner ⟨12848,by decide⟩) 144 (⟨18918743,26214400,by decide,by decide⟩ : ℚ) (⟨7981757,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12848_valid endpointValue12849_valid endpointPass12848_10
theorem atomReplay12848 : Numerics.SpanFeatureBounds (atomOwner ⟨12848,by decide⟩) (atomSpan ⟨12848,by decide⟩) (atomLeft ⟨12848,by decide⟩) (atomRight ⟨12848,by decide⟩) := by
  have hs : atomSpan ⟨12848,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12848,by decide⟩ = (⟨18918743,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12848,by decide⟩ = (⟨7981757,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12848_0_0j0
  · exact n12848_0_0j1
  · exact n12848_0_0j2
  · exact n12848_0_0j3
  · exact n12848_0_0j4
  · exact n12848_0_0j5
  · exact n12848_0_0j6
  · exact n12848_0_0j7
  · exact n12848_0_0j8
  · exact n12848_0_0j9
  · exact n12848_0_0j10
private theorem n12849_0_0j0 : SpanFeatureComponent (atomOwner ⟨12849,by decide⟩) 144 (⟨7981757,11059200,by decide,by decide⟩ : ℚ) (⟨102171791,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12849_0_0v (by simp) n12849_0_0t0
private theorem n12849_0_0j1 : SpanFeatureComponent (atomOwner ⟨12849,by decide⟩) 144 (⟨7981757,11059200,by decide,by decide⟩ : ℚ) (⟨102171791,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12849_0_0v (by simp) n12849_0_0t1
private theorem n12849_0_0j2 : SpanFeatureComponent (atomOwner ⟨12849,by decide⟩) 144 (⟨7981757,11059200,by decide,by decide⟩ : ℚ) (⟨102171791,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12849_0_0v (by simp) n12849_0_0t2
private theorem n12849_0_0j3 : SpanFeatureComponent (atomOwner ⟨12849,by decide⟩) 144 (⟨7981757,11059200,by decide,by decide⟩ : ℚ) (⟨102171791,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12849_0_0v (by simp) n12849_0_0t3
private theorem n12849_0_0j5 : SpanFeatureComponent (atomOwner ⟨12849,by decide⟩) 144 (⟨7981757,11059200,by decide,by decide⟩ : ℚ) (⟨102171791,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12849_0_0v (by simp) n12849_0_0t5
private theorem n12849_0_0j6 : SpanFeatureComponent (atomOwner ⟨12849,by decide⟩) 144 (⟨7981757,11059200,by decide,by decide⟩ : ℚ) (⟨102171791,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12849_0_0v (fun _ => activeSpan144) n12849_0_0t6
private theorem n12849_0_0j7 : SpanFeatureComponent (atomOwner ⟨12849,by decide⟩) 144 (⟨7981757,11059200,by decide,by decide⟩ : ℚ) (⟨102171791,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12849_0_0v (by simp) n12849_0_0t7
private theorem n12849_0_0j8 : SpanFeatureComponent (atomOwner ⟨12849,by decide⟩) 144 (⟨7981757,11059200,by decide,by decide⟩ : ℚ) (⟨102171791,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12849_0_0v (by simp) n12849_0_0t8
private theorem n12849_0_0j9 : SpanFeatureComponent (atomOwner ⟨12849,by decide⟩) 144 (⟨7981757,11059200,by decide,by decide⟩ : ℚ) (⟨102171791,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12849_0_0v (by simp) n12849_0_0t9
private theorem n12849_0_0j4 : SpanFeatureComponent (atomOwner ⟨12849,by decide⟩) 144 (⟨7981757,11059200,by decide,by decide⟩ : ℚ) (⟨102171791,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12849_valid endpointValue12850_valid endpointPass12849_4
private theorem n12849_0_0j10 : SpanFeatureComponent (atomOwner ⟨12849,by decide⟩) 144 (⟨7981757,11059200,by decide,by decide⟩ : ℚ) (⟨102171791,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12849_valid endpointValue12850_valid endpointPass12849_10
theorem atomReplay12849 : Numerics.SpanFeatureBounds (atomOwner ⟨12849,by decide⟩) (atomSpan ⟨12849,by decide⟩) (atomLeft ⟨12849,by decide⟩) (atomRight ⟨12849,by decide⟩) := by
  have hs : atomSpan ⟨12849,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12849,by decide⟩ = (⟨7981757,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12849,by decide⟩ = (⟨102171791,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12849_0_0j0
  · exact n12849_0_0j1
  · exact n12849_0_0j2
  · exact n12849_0_0j3
  · exact n12849_0_0j4
  · exact n12849_0_0j5
  · exact n12849_0_0j6
  · exact n12849_0_0j7
  · exact n12849_0_0j8
  · exact n12849_0_0j9
  · exact n12849_0_0j10
private theorem n12850_0_0j0 : SpanFeatureComponent (atomOwner ⟨12850,by decide⟩) 144 (⟨102171791,141557760,by decide,by decide⟩ : ℚ) (⟨2365211,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12850_0_0v (by simp) n12850_0_0t0
private theorem n12850_0_0j1 : SpanFeatureComponent (atomOwner ⟨12850,by decide⟩) 144 (⟨102171791,141557760,by decide,by decide⟩ : ℚ) (⟨2365211,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12850_0_0v (by simp) n12850_0_0t1
private theorem n12850_0_0j2 : SpanFeatureComponent (atomOwner ⟨12850,by decide⟩) 144 (⟨102171791,141557760,by decide,by decide⟩ : ℚ) (⟨2365211,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12850_0_0v (by simp) n12850_0_0t2
private theorem n12850_0_0j3 : SpanFeatureComponent (atomOwner ⟨12850,by decide⟩) 144 (⟨102171791,141557760,by decide,by decide⟩ : ℚ) (⟨2365211,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12850_0_0v (by simp) n12850_0_0t3
private theorem n12850_0_0j5 : SpanFeatureComponent (atomOwner ⟨12850,by decide⟩) 144 (⟨102171791,141557760,by decide,by decide⟩ : ℚ) (⟨2365211,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12850_0_0v (by simp) n12850_0_0t5
private theorem n12850_0_0j6 : SpanFeatureComponent (atomOwner ⟨12850,by decide⟩) 144 (⟨102171791,141557760,by decide,by decide⟩ : ℚ) (⟨2365211,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12850_0_0v (fun _ => activeSpan144) n12850_0_0t6
private theorem n12850_0_0j7 : SpanFeatureComponent (atomOwner ⟨12850,by decide⟩) 144 (⟨102171791,141557760,by decide,by decide⟩ : ℚ) (⟨2365211,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12850_0_0v (by simp) n12850_0_0t7
private theorem n12850_0_0j8 : SpanFeatureComponent (atomOwner ⟨12850,by decide⟩) 144 (⟨102171791,141557760,by decide,by decide⟩ : ℚ) (⟨2365211,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12850_0_0v (by simp) n12850_0_0t8
private theorem n12850_0_0j9 : SpanFeatureComponent (atomOwner ⟨12850,by decide⟩) 144 (⟨102171791,141557760,by decide,by decide⟩ : ℚ) (⟨2365211,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12850_0_0v (by simp) n12850_0_0t9
private theorem n12850_0_0j4 : SpanFeatureComponent (atomOwner ⟨12850,by decide⟩) 144 (⟨102171791,141557760,by decide,by decide⟩ : ℚ) (⟨2365211,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12850_valid endpointValue12851_valid endpointPass12850_4
private theorem n12850_0_0j10 : SpanFeatureComponent (atomOwner ⟨12850,by decide⟩) 144 (⟨102171791,141557760,by decide,by decide⟩ : ℚ) (⟨2365211,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12850_valid endpointValue12851_valid endpointPass12850_10
theorem atomReplay12850 : Numerics.SpanFeatureBounds (atomOwner ⟨12850,by decide⟩) (atomSpan ⟨12850,by decide⟩) (atomLeft ⟨12850,by decide⟩) (atomRight ⟨12850,by decide⟩) := by
  have hs : atomSpan ⟨12850,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12850,by decide⟩ = (⟨102171791,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12850,by decide⟩ = (⟨2365211,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12850_0_0j0
  · exact n12850_0_0j1
  · exact n12850_0_0j2
  · exact n12850_0_0j3
  · exact n12850_0_0j4
  · exact n12850_0_0j5
  · exact n12850_0_0j6
  · exact n12850_0_0j7
  · exact n12850_0_0j8
  · exact n12850_0_0j9
  · exact n12850_0_0j10
private theorem n12851_0_0j0 : SpanFeatureComponent (atomOwner ⟨12851,by decide⟩) 144 (⟨2365211,3276800,by decide,by decide⟩ : ℚ) (⟨102182461,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12851_0_0v (by simp) n12851_0_0t0
private theorem n12851_0_0j1 : SpanFeatureComponent (atomOwner ⟨12851,by decide⟩) 144 (⟨2365211,3276800,by decide,by decide⟩ : ℚ) (⟨102182461,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12851_0_0v (by simp) n12851_0_0t1
private theorem n12851_0_0j2 : SpanFeatureComponent (atomOwner ⟨12851,by decide⟩) 144 (⟨2365211,3276800,by decide,by decide⟩ : ℚ) (⟨102182461,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12851_0_0v (by simp) n12851_0_0t2
private theorem n12851_0_0j3 : SpanFeatureComponent (atomOwner ⟨12851,by decide⟩) 144 (⟨2365211,3276800,by decide,by decide⟩ : ℚ) (⟨102182461,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12851_0_0v (by simp) n12851_0_0t3
private theorem n12851_0_0j5 : SpanFeatureComponent (atomOwner ⟨12851,by decide⟩) 144 (⟨2365211,3276800,by decide,by decide⟩ : ℚ) (⟨102182461,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12851_0_0v (by simp) n12851_0_0t5
private theorem n12851_0_0j6 : SpanFeatureComponent (atomOwner ⟨12851,by decide⟩) 144 (⟨2365211,3276800,by decide,by decide⟩ : ℚ) (⟨102182461,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12851_0_0v (fun _ => activeSpan144) n12851_0_0t6
private theorem n12851_0_0j7 : SpanFeatureComponent (atomOwner ⟨12851,by decide⟩) 144 (⟨2365211,3276800,by decide,by decide⟩ : ℚ) (⟨102182461,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12851_0_0v (by simp) n12851_0_0t7
private theorem n12851_0_0j8 : SpanFeatureComponent (atomOwner ⟨12851,by decide⟩) 144 (⟨2365211,3276800,by decide,by decide⟩ : ℚ) (⟨102182461,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12851_0_0v (by simp) n12851_0_0t8
private theorem n12851_0_0j9 : SpanFeatureComponent (atomOwner ⟨12851,by decide⟩) 144 (⟨2365211,3276800,by decide,by decide⟩ : ℚ) (⟨102182461,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12851_0_0v (by simp) n12851_0_0t9
private theorem n12851_0_0j4 : SpanFeatureComponent (atomOwner ⟨12851,by decide⟩) 144 (⟨2365211,3276800,by decide,by decide⟩ : ℚ) (⟨102182461,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12851_valid endpointValue12852_valid endpointPass12851_4
private theorem n12851_0_0j10 : SpanFeatureComponent (atomOwner ⟨12851,by decide⟩) 144 (⟨2365211,3276800,by decide,by decide⟩ : ℚ) (⟨102182461,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12851_valid endpointValue12852_valid endpointPass12851_10
theorem atomReplay12851 : Numerics.SpanFeatureBounds (atomOwner ⟨12851,by decide⟩) (atomSpan ⟨12851,by decide⟩) (atomLeft ⟨12851,by decide⟩) (atomRight ⟨12851,by decide⟩) := by
  have hs : atomSpan ⟨12851,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12851,by decide⟩ = (⟨2365211,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12851,by decide⟩ = (⟨102182461,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12851_0_0j0
  · exact n12851_0_0j1
  · exact n12851_0_0j2
  · exact n12851_0_0j3
  · exact n12851_0_0j4
  · exact n12851_0_0j5
  · exact n12851_0_0j6
  · exact n12851_0_0j7
  · exact n12851_0_0j8
  · exact n12851_0_0j9
  · exact n12851_0_0j10
private theorem n12852_0_0j0 : SpanFeatureComponent (atomOwner ⟨12852,by decide⟩) 144 (⟨102182461,141557760,by decide,by decide⟩ : ℚ) (⟨124741,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12852_0_0v (by simp) n12852_0_0t0
private theorem n12852_0_0j1 : SpanFeatureComponent (atomOwner ⟨12852,by decide⟩) 144 (⟨102182461,141557760,by decide,by decide⟩ : ℚ) (⟨124741,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12852_0_0v (by simp) n12852_0_0t1
private theorem n12852_0_0j2 : SpanFeatureComponent (atomOwner ⟨12852,by decide⟩) 144 (⟨102182461,141557760,by decide,by decide⟩ : ℚ) (⟨124741,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12852_0_0v (by simp) n12852_0_0t2
private theorem n12852_0_0j3 : SpanFeatureComponent (atomOwner ⟨12852,by decide⟩) 144 (⟨102182461,141557760,by decide,by decide⟩ : ℚ) (⟨124741,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12852_0_0v (by simp) n12852_0_0t3
private theorem n12852_0_0j5 : SpanFeatureComponent (atomOwner ⟨12852,by decide⟩) 144 (⟨102182461,141557760,by decide,by decide⟩ : ℚ) (⟨124741,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12852_0_0v (by simp) n12852_0_0t5
private theorem n12852_0_0j6 : SpanFeatureComponent (atomOwner ⟨12852,by decide⟩) 144 (⟨102182461,141557760,by decide,by decide⟩ : ℚ) (⟨124741,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12852_0_0v (fun _ => activeSpan144) n12852_0_0t6
private theorem n12852_0_0j7 : SpanFeatureComponent (atomOwner ⟨12852,by decide⟩) 144 (⟨102182461,141557760,by decide,by decide⟩ : ℚ) (⟨124741,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12852_0_0v (by simp) n12852_0_0t7
private theorem n12852_0_0j8 : SpanFeatureComponent (atomOwner ⟨12852,by decide⟩) 144 (⟨102182461,141557760,by decide,by decide⟩ : ℚ) (⟨124741,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12852_0_0v (by simp) n12852_0_0t8
private theorem n12852_0_0j9 : SpanFeatureComponent (atomOwner ⟨12852,by decide⟩) 144 (⟨102182461,141557760,by decide,by decide⟩ : ℚ) (⟨124741,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12852_0_0v (by simp) n12852_0_0t9
private theorem n12852_0_0j4 : SpanFeatureComponent (atomOwner ⟨12852,by decide⟩) 144 (⟨102182461,141557760,by decide,by decide⟩ : ℚ) (⟨124741,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12852_valid endpointValue12853_valid endpointPass12852_4
private theorem n12852_0_0j10 : SpanFeatureComponent (atomOwner ⟨12852,by decide⟩) 144 (⟨102182461,141557760,by decide,by decide⟩ : ℚ) (⟨124741,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12852_valid endpointValue12853_valid endpointPass12852_10
theorem atomReplay12852 : Numerics.SpanFeatureBounds (atomOwner ⟨12852,by decide⟩) (atomSpan ⟨12852,by decide⟩) (atomLeft ⟨12852,by decide⟩) (atomRight ⟨12852,by decide⟩) := by
  have hs : atomSpan ⟨12852,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12852,by decide⟩ = (⟨102182461,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12852,by decide⟩ = (⟨124741,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12852_0_0j0
  · exact n12852_0_0j1
  · exact n12852_0_0j2
  · exact n12852_0_0j3
  · exact n12852_0_0j4
  · exact n12852_0_0j5
  · exact n12852_0_0j6
  · exact n12852_0_0j7
  · exact n12852_0_0j8
  · exact n12852_0_0j9
  · exact n12852_0_0j10
private theorem n12853_0_0j0 : SpanFeatureComponent (atomOwner ⟨12853,by decide⟩) 144 (⟨124741,172800,by decide,by decide⟩ : ℚ) (⟨18924669,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12853_0_0v (by simp) n12853_0_0t0
private theorem n12853_0_0j1 : SpanFeatureComponent (atomOwner ⟨12853,by decide⟩) 144 (⟨124741,172800,by decide,by decide⟩ : ℚ) (⟨18924669,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12853_0_0v (by simp) n12853_0_0t1
private theorem n12853_0_0j2 : SpanFeatureComponent (atomOwner ⟨12853,by decide⟩) 144 (⟨124741,172800,by decide,by decide⟩ : ℚ) (⟨18924669,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12853_0_0v (by simp) n12853_0_0t2
private theorem n12853_0_0j3 : SpanFeatureComponent (atomOwner ⟨12853,by decide⟩) 144 (⟨124741,172800,by decide,by decide⟩ : ℚ) (⟨18924669,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12853_0_0v (by simp) n12853_0_0t3
private theorem n12853_0_0j5 : SpanFeatureComponent (atomOwner ⟨12853,by decide⟩) 144 (⟨124741,172800,by decide,by decide⟩ : ℚ) (⟨18924669,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12853_0_0v (by simp) n12853_0_0t5
private theorem n12853_0_0j6 : SpanFeatureComponent (atomOwner ⟨12853,by decide⟩) 144 (⟨124741,172800,by decide,by decide⟩ : ℚ) (⟨18924669,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12853_0_0v (fun _ => activeSpan144) n12853_0_0t6
private theorem n12853_0_0j7 : SpanFeatureComponent (atomOwner ⟨12853,by decide⟩) 144 (⟨124741,172800,by decide,by decide⟩ : ℚ) (⟨18924669,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12853_0_0v (by simp) n12853_0_0t7
private theorem n12853_0_0j8 : SpanFeatureComponent (atomOwner ⟨12853,by decide⟩) 144 (⟨124741,172800,by decide,by decide⟩ : ℚ) (⟨18924669,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12853_0_0v (by simp) n12853_0_0t8
private theorem n12853_0_0j9 : SpanFeatureComponent (atomOwner ⟨12853,by decide⟩) 144 (⟨124741,172800,by decide,by decide⟩ : ℚ) (⟨18924669,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12853_0_0v (by simp) n12853_0_0t9
private theorem n12853_0_0j4 : SpanFeatureComponent (atomOwner ⟨12853,by decide⟩) 144 (⟨124741,172800,by decide,by decide⟩ : ℚ) (⟨18924669,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12853_valid endpointValue12854_valid endpointPass12853_4
private theorem n12853_0_0j10 : SpanFeatureComponent (atomOwner ⟨12853,by decide⟩) 144 (⟨124741,172800,by decide,by decide⟩ : ℚ) (⟨18924669,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12853_valid endpointValue12854_valid endpointPass12853_10
theorem atomReplay12853 : Numerics.SpanFeatureBounds (atomOwner ⟨12853,by decide⟩) (atomSpan ⟨12853,by decide⟩) (atomLeft ⟨12853,by decide⟩) (atomRight ⟨12853,by decide⟩) := by
  have hs : atomSpan ⟨12853,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12853,by decide⟩ = (⟨124741,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12853,by decide⟩ = (⟨18924669,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12853_0_0j0
  · exact n12853_0_0j1
  · exact n12853_0_0j2
  · exact n12853_0_0j3
  · exact n12853_0_0j4
  · exact n12853_0_0j5
  · exact n12853_0_0j6
  · exact n12853_0_0j7
  · exact n12853_0_0j8
  · exact n12853_0_0j9
  · exact n12853_0_0j10
private theorem n12854_0_0j0 : SpanFeatureComponent (atomOwner ⟨12854,by decide⟩) 144 (⟨18924669,26214400,by decide,by decide⟩ : ℚ) (⟨12774827,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12854_0_0v (by simp) n12854_0_0t0
private theorem n12854_0_0j1 : SpanFeatureComponent (atomOwner ⟨12854,by decide⟩) 144 (⟨18924669,26214400,by decide,by decide⟩ : ℚ) (⟨12774827,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12854_0_0v (by simp) n12854_0_0t1
private theorem n12854_0_0j2 : SpanFeatureComponent (atomOwner ⟨12854,by decide⟩) 144 (⟨18924669,26214400,by decide,by decide⟩ : ℚ) (⟨12774827,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12854_0_0v (by simp) n12854_0_0t2
private theorem n12854_0_0j3 : SpanFeatureComponent (atomOwner ⟨12854,by decide⟩) 144 (⟨18924669,26214400,by decide,by decide⟩ : ℚ) (⟨12774827,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12854_0_0v (by simp) n12854_0_0t3
private theorem n12854_0_0j5 : SpanFeatureComponent (atomOwner ⟨12854,by decide⟩) 144 (⟨18924669,26214400,by decide,by decide⟩ : ℚ) (⟨12774827,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12854_0_0v (by simp) n12854_0_0t5
private theorem n12854_0_0j6 : SpanFeatureComponent (atomOwner ⟨12854,by decide⟩) 144 (⟨18924669,26214400,by decide,by decide⟩ : ℚ) (⟨12774827,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12854_0_0v (fun _ => activeSpan144) n12854_0_0t6
private theorem n12854_0_0j7 : SpanFeatureComponent (atomOwner ⟨12854,by decide⟩) 144 (⟨18924669,26214400,by decide,by decide⟩ : ℚ) (⟨12774827,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12854_0_0v (by simp) n12854_0_0t7
private theorem n12854_0_0j8 : SpanFeatureComponent (atomOwner ⟨12854,by decide⟩) 144 (⟨18924669,26214400,by decide,by decide⟩ : ℚ) (⟨12774827,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12854_0_0v (by simp) n12854_0_0t8
private theorem n12854_0_0j9 : SpanFeatureComponent (atomOwner ⟨12854,by decide⟩) 144 (⟨18924669,26214400,by decide,by decide⟩ : ℚ) (⟨12774827,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12854_0_0v (by simp) n12854_0_0t9
private theorem n12854_0_0j4 : SpanFeatureComponent (atomOwner ⟨12854,by decide⟩) 144 (⟨18924669,26214400,by decide,by decide⟩ : ℚ) (⟨12774827,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12854_valid endpointValue12855_valid endpointPass12854_4
private theorem n12854_0_0j10 : SpanFeatureComponent (atomOwner ⟨12854,by decide⟩) 144 (⟨18924669,26214400,by decide,by decide⟩ : ℚ) (⟨12774827,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12854_valid endpointValue12855_valid endpointPass12854_10
theorem atomReplay12854 : Numerics.SpanFeatureBounds (atomOwner ⟨12854,by decide⟩) (atomSpan ⟨12854,by decide⟩) (atomLeft ⟨12854,by decide⟩) (atomRight ⟨12854,by decide⟩) := by
  have hs : atomSpan ⟨12854,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12854,by decide⟩ = (⟨18924669,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12854,by decide⟩ = (⟨12774827,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12854_0_0j0
  · exact n12854_0_0j1
  · exact n12854_0_0j2
  · exact n12854_0_0j3
  · exact n12854_0_0j4
  · exact n12854_0_0j5
  · exact n12854_0_0j6
  · exact n12854_0_0j7
  · exact n12854_0_0j8
  · exact n12854_0_0j9
  · exact n12854_0_0j10
private theorem n12855_0_0j0 : SpanFeatureComponent (atomOwner ⟨12855,by decide⟩) 144 (⟨12774827,17694720,by decide,by decide⟩ : ℚ) (⟨511020181,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12855_0_0v (by simp) n12855_0_0t0
private theorem n12855_0_0j1 : SpanFeatureComponent (atomOwner ⟨12855,by decide⟩) 144 (⟨12774827,17694720,by decide,by decide⟩ : ℚ) (⟨511020181,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12855_0_0v (by simp) n12855_0_0t1
private theorem n12855_0_0j2 : SpanFeatureComponent (atomOwner ⟨12855,by decide⟩) 144 (⟨12774827,17694720,by decide,by decide⟩ : ℚ) (⟨511020181,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12855_0_0v (by simp) n12855_0_0t2
private theorem n12855_0_0j3 : SpanFeatureComponent (atomOwner ⟨12855,by decide⟩) 144 (⟨12774827,17694720,by decide,by decide⟩ : ℚ) (⟨511020181,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12855_0_0v (by simp) n12855_0_0t3
private theorem n12855_0_0j5 : SpanFeatureComponent (atomOwner ⟨12855,by decide⟩) 144 (⟨12774827,17694720,by decide,by decide⟩ : ℚ) (⟨511020181,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12855_0_0v (by simp) n12855_0_0t5
private theorem n12855_0_0j6 : SpanFeatureComponent (atomOwner ⟨12855,by decide⟩) 144 (⟨12774827,17694720,by decide,by decide⟩ : ℚ) (⟨511020181,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12855_0_0v (fun _ => activeSpan144) n12855_0_0t6
private theorem n12855_0_0j7 : SpanFeatureComponent (atomOwner ⟨12855,by decide⟩) 144 (⟨12774827,17694720,by decide,by decide⟩ : ℚ) (⟨511020181,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12855_0_0v (by simp) n12855_0_0t7
private theorem n12855_0_0j8 : SpanFeatureComponent (atomOwner ⟨12855,by decide⟩) 144 (⟨12774827,17694720,by decide,by decide⟩ : ℚ) (⟨511020181,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12855_0_0v (by simp) n12855_0_0t8
private theorem n12855_0_0j9 : SpanFeatureComponent (atomOwner ⟨12855,by decide⟩) 144 (⟨12774827,17694720,by decide,by decide⟩ : ℚ) (⟨511020181,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12855_0_0v (by simp) n12855_0_0t9
private theorem n12855_0_0j4 : SpanFeatureComponent (atomOwner ⟨12855,by decide⟩) 144 (⟨12774827,17694720,by decide,by decide⟩ : ℚ) (⟨511020181,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12855_valid endpointValue12856_valid endpointPass12855_4
private theorem n12855_0_0j10 : SpanFeatureComponent (atomOwner ⟨12855,by decide⟩) 144 (⟨12774827,17694720,by decide,by decide⟩ : ℚ) (⟨511020181,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12855_valid endpointValue12856_valid endpointPass12855_10
theorem atomReplay12855 : Numerics.SpanFeatureBounds (atomOwner ⟨12855,by decide⟩) (atomSpan ⟨12855,by decide⟩) (atomLeft ⟨12855,by decide⟩) (atomRight ⟨12855,by decide⟩) := by
  have hs : atomSpan ⟨12855,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12855,by decide⟩ = (⟨12774827,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12855,by decide⟩ = (⟨511020181,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12855_0_0j0
  · exact n12855_0_0j1
  · exact n12855_0_0j2
  · exact n12855_0_0j3
  · exact n12855_0_0j4
  · exact n12855_0_0j5
  · exact n12855_0_0j6
  · exact n12855_0_0j7
  · exact n12855_0_0j8
  · exact n12855_0_0j9
  · exact n12855_0_0j10
private theorem n12856_0_0j0 : SpanFeatureComponent (atomOwner ⟨12856,by decide⟩) 144 (⟨511020181,707788800,by decide,by decide⟩ : ℚ) (⟨59149,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12856_0_0v (by simp) n12856_0_0t0
private theorem n12856_0_0j1 : SpanFeatureComponent (atomOwner ⟨12856,by decide⟩) 144 (⟨511020181,707788800,by decide,by decide⟩ : ℚ) (⟨59149,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12856_0_0v (by simp) n12856_0_0t1
private theorem n12856_0_0j2 : SpanFeatureComponent (atomOwner ⟨12856,by decide⟩) 144 (⟨511020181,707788800,by decide,by decide⟩ : ℚ) (⟨59149,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12856_0_0v (by simp) n12856_0_0t2
private theorem n12856_0_0j3 : SpanFeatureComponent (atomOwner ⟨12856,by decide⟩) 144 (⟨511020181,707788800,by decide,by decide⟩ : ℚ) (⟨59149,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12856_0_0v (by simp) n12856_0_0t3
private theorem n12856_0_0j5 : SpanFeatureComponent (atomOwner ⟨12856,by decide⟩) 144 (⟨511020181,707788800,by decide,by decide⟩ : ℚ) (⟨59149,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12856_0_0v (by simp) n12856_0_0t5
private theorem n12856_0_0j6 : SpanFeatureComponent (atomOwner ⟨12856,by decide⟩) 144 (⟨511020181,707788800,by decide,by decide⟩ : ℚ) (⟨59149,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12856_0_0v (fun _ => activeSpan144) n12856_0_0t6
private theorem n12856_0_0j7 : SpanFeatureComponent (atomOwner ⟨12856,by decide⟩) 144 (⟨511020181,707788800,by decide,by decide⟩ : ℚ) (⟨59149,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12856_0_0v (by simp) n12856_0_0t7
private theorem n12856_0_0j8 : SpanFeatureComponent (atomOwner ⟨12856,by decide⟩) 144 (⟨511020181,707788800,by decide,by decide⟩ : ℚ) (⟨59149,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12856_0_0v (by simp) n12856_0_0t8
private theorem n12856_0_0j9 : SpanFeatureComponent (atomOwner ⟨12856,by decide⟩) 144 (⟨511020181,707788800,by decide,by decide⟩ : ℚ) (⟨59149,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12856_0_0v (by simp) n12856_0_0t9
private theorem n12856_0_0j4 : SpanFeatureComponent (atomOwner ⟨12856,by decide⟩) 144 (⟨511020181,707788800,by decide,by decide⟩ : ℚ) (⟨59149,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12856_valid endpointValue12857_valid endpointPass12856_4
private theorem n12856_0_0j10 : SpanFeatureComponent (atomOwner ⟨12856,by decide⟩) 144 (⟨511020181,707788800,by decide,by decide⟩ : ℚ) (⟨59149,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12856_valid endpointValue12857_valid endpointPass12856_10
theorem atomReplay12856 : Numerics.SpanFeatureBounds (atomOwner ⟨12856,by decide⟩) (atomSpan ⟨12856,by decide⟩) (atomLeft ⟨12856,by decide⟩) (atomRight ⟨12856,by decide⟩) := by
  have hs : atomSpan ⟨12856,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12856,by decide⟩ = (⟨511020181,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12856,by decide⟩ = (⟨59149,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12856_0_0j0
  · exact n12856_0_0j1
  · exact n12856_0_0j2
  · exact n12856_0_0j3
  · exact n12856_0_0j4
  · exact n12856_0_0j5
  · exact n12856_0_0j6
  · exact n12856_0_0j7
  · exact n12856_0_0j8
  · exact n12856_0_0j9
  · exact n12856_0_0j10
private theorem n12857_0_0j0 : SpanFeatureComponent (atomOwner ⟨12857,by decide⟩) 144 (⟨59149,81920,by decide,by decide⟩ : ℚ) (⟨511074611,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12857_0_0v (by simp) n12857_0_0t0
private theorem n12857_0_0j1 : SpanFeatureComponent (atomOwner ⟨12857,by decide⟩) 144 (⟨59149,81920,by decide,by decide⟩ : ℚ) (⟨511074611,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12857_0_0v (by simp) n12857_0_0t1
private theorem n12857_0_0j2 : SpanFeatureComponent (atomOwner ⟨12857,by decide⟩) 144 (⟨59149,81920,by decide,by decide⟩ : ℚ) (⟨511074611,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12857_0_0v (by simp) n12857_0_0t2
private theorem n12857_0_0j3 : SpanFeatureComponent (atomOwner ⟨12857,by decide⟩) 144 (⟨59149,81920,by decide,by decide⟩ : ℚ) (⟨511074611,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12857_0_0v (by simp) n12857_0_0t3
private theorem n12857_0_0j5 : SpanFeatureComponent (atomOwner ⟨12857,by decide⟩) 144 (⟨59149,81920,by decide,by decide⟩ : ℚ) (⟨511074611,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12857_0_0v (by simp) n12857_0_0t5
private theorem n12857_0_0j6 : SpanFeatureComponent (atomOwner ⟨12857,by decide⟩) 144 (⟨59149,81920,by decide,by decide⟩ : ℚ) (⟨511074611,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12857_0_0v (fun _ => activeSpan144) n12857_0_0t6
private theorem n12857_0_0j7 : SpanFeatureComponent (atomOwner ⟨12857,by decide⟩) 144 (⟨59149,81920,by decide,by decide⟩ : ℚ) (⟨511074611,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12857_0_0v (by simp) n12857_0_0t7
private theorem n12857_0_0j8 : SpanFeatureComponent (atomOwner ⟨12857,by decide⟩) 144 (⟨59149,81920,by decide,by decide⟩ : ℚ) (⟨511074611,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12857_0_0v (by simp) n12857_0_0t8
private theorem n12857_0_0j9 : SpanFeatureComponent (atomOwner ⟨12857,by decide⟩) 144 (⟨59149,81920,by decide,by decide⟩ : ℚ) (⟨511074611,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12857_0_0v (by simp) n12857_0_0t9
private theorem n12857_0_0j4 : SpanFeatureComponent (atomOwner ⟨12857,by decide⟩) 144 (⟨59149,81920,by decide,by decide⟩ : ℚ) (⟨511074611,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12857_valid endpointValue12858_valid endpointPass12857_4
private theorem n12857_0_0j10 : SpanFeatureComponent (atomOwner ⟨12857,by decide⟩) 144 (⟨59149,81920,by decide,by decide⟩ : ℚ) (⟨511074611,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12857_valid endpointValue12858_valid endpointPass12857_10
theorem atomReplay12857 : Numerics.SpanFeatureBounds (atomOwner ⟨12857,by decide⟩) (atomSpan ⟨12857,by decide⟩) (atomLeft ⟨12857,by decide⟩) (atomRight ⟨12857,by decide⟩) := by
  have hs : atomSpan ⟨12857,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12857,by decide⟩ = (⟨59149,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12857,by decide⟩ = (⟨511074611,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12857_0_0j0
  · exact n12857_0_0j1
  · exact n12857_0_0j2
  · exact n12857_0_0j3
  · exact n12857_0_0j4
  · exact n12857_0_0j5
  · exact n12857_0_0j6
  · exact n12857_0_0j7
  · exact n12857_0_0j8
  · exact n12857_0_0j9
  · exact n12857_0_0j10
private theorem n12858_0_0j0 : SpanFeatureComponent (atomOwner ⟨12858,by decide⟩) 144 (⟨511074611,707788800,by decide,by decide⟩ : ℚ) (⟨63887741,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12858_0_0v (by simp) n12858_0_0t0
private theorem n12858_0_0j1 : SpanFeatureComponent (atomOwner ⟨12858,by decide⟩) 144 (⟨511074611,707788800,by decide,by decide⟩ : ℚ) (⟨63887741,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12858_0_0v (by simp) n12858_0_0t1
private theorem n12858_0_0j2 : SpanFeatureComponent (atomOwner ⟨12858,by decide⟩) 144 (⟨511074611,707788800,by decide,by decide⟩ : ℚ) (⟨63887741,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12858_0_0v (by simp) n12858_0_0t2
private theorem n12858_0_0j3 : SpanFeatureComponent (atomOwner ⟨12858,by decide⟩) 144 (⟨511074611,707788800,by decide,by decide⟩ : ℚ) (⟨63887741,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12858_0_0v (by simp) n12858_0_0t3
private theorem n12858_0_0j5 : SpanFeatureComponent (atomOwner ⟨12858,by decide⟩) 144 (⟨511074611,707788800,by decide,by decide⟩ : ℚ) (⟨63887741,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12858_0_0v (by simp) n12858_0_0t5
private theorem n12858_0_0j6 : SpanFeatureComponent (atomOwner ⟨12858,by decide⟩) 144 (⟨511074611,707788800,by decide,by decide⟩ : ℚ) (⟨63887741,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12858_0_0v (fun _ => activeSpan144) n12858_0_0t6
private theorem n12858_0_0j7 : SpanFeatureComponent (atomOwner ⟨12858,by decide⟩) 144 (⟨511074611,707788800,by decide,by decide⟩ : ℚ) (⟨63887741,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12858_0_0v (by simp) n12858_0_0t7
private theorem n12858_0_0j8 : SpanFeatureComponent (atomOwner ⟨12858,by decide⟩) 144 (⟨511074611,707788800,by decide,by decide⟩ : ℚ) (⟨63887741,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12858_0_0v (by simp) n12858_0_0t8
private theorem n12858_0_0j9 : SpanFeatureComponent (atomOwner ⟨12858,by decide⟩) 144 (⟨511074611,707788800,by decide,by decide⟩ : ℚ) (⟨63887741,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12858_0_0v (by simp) n12858_0_0t9
private theorem n12858_0_0j4 : SpanFeatureComponent (atomOwner ⟨12858,by decide⟩) 144 (⟨511074611,707788800,by decide,by decide⟩ : ℚ) (⟨63887741,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12858_valid endpointValue12859_valid endpointPass12858_4
private theorem n12858_0_0j10 : SpanFeatureComponent (atomOwner ⟨12858,by decide⟩) 144 (⟨511074611,707788800,by decide,by decide⟩ : ℚ) (⟨63887741,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12858_valid endpointValue12859_valid endpointPass12858_10
theorem atomReplay12858 : Numerics.SpanFeatureBounds (atomOwner ⟨12858,by decide⟩) (atomSpan ⟨12858,by decide⟩) (atomLeft ⟨12858,by decide⟩) (atomRight ⟨12858,by decide⟩) := by
  have hs : atomSpan ⟨12858,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12858,by decide⟩ = (⟨511074611,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12858,by decide⟩ = (⟨63887741,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12858_0_0j0
  · exact n12858_0_0j1
  · exact n12858_0_0j2
  · exact n12858_0_0j3
  · exact n12858_0_0j4
  · exact n12858_0_0j5
  · exact n12858_0_0j6
  · exact n12858_0_0j7
  · exact n12858_0_0j8
  · exact n12858_0_0j9
  · exact n12858_0_0j10
private theorem n12859_0_0j0 : SpanFeatureComponent (atomOwner ⟨12859,by decide⟩) 144 (⟨63887741,88473600,by decide,by decide⟩ : ℚ) (⟨3786143,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12859_0_0v (by simp) n12859_0_0t0
private theorem n12859_0_0j1 : SpanFeatureComponent (atomOwner ⟨12859,by decide⟩) 144 (⟨63887741,88473600,by decide,by decide⟩ : ℚ) (⟨3786143,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12859_0_0v (by simp) n12859_0_0t1
private theorem n12859_0_0j2 : SpanFeatureComponent (atomOwner ⟨12859,by decide⟩) 144 (⟨63887741,88473600,by decide,by decide⟩ : ℚ) (⟨3786143,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12859_0_0v (by simp) n12859_0_0t2
private theorem n12859_0_0j3 : SpanFeatureComponent (atomOwner ⟨12859,by decide⟩) 144 (⟨63887741,88473600,by decide,by decide⟩ : ℚ) (⟨3786143,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12859_0_0v (by simp) n12859_0_0t3
private theorem n12859_0_0j5 : SpanFeatureComponent (atomOwner ⟨12859,by decide⟩) 144 (⟨63887741,88473600,by decide,by decide⟩ : ℚ) (⟨3786143,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12859_0_0v (by simp) n12859_0_0t5
private theorem n12859_0_0j6 : SpanFeatureComponent (atomOwner ⟨12859,by decide⟩) 144 (⟨63887741,88473600,by decide,by decide⟩ : ℚ) (⟨3786143,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12859_0_0v (fun _ => activeSpan144) n12859_0_0t6
private theorem n12859_0_0j7 : SpanFeatureComponent (atomOwner ⟨12859,by decide⟩) 144 (⟨63887741,88473600,by decide,by decide⟩ : ℚ) (⟨3786143,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12859_0_0v (by simp) n12859_0_0t7
private theorem n12859_0_0j8 : SpanFeatureComponent (atomOwner ⟨12859,by decide⟩) 144 (⟨63887741,88473600,by decide,by decide⟩ : ℚ) (⟨3786143,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12859_0_0v (by simp) n12859_0_0t8
private theorem n12859_0_0j9 : SpanFeatureComponent (atomOwner ⟨12859,by decide⟩) 144 (⟨63887741,88473600,by decide,by decide⟩ : ℚ) (⟨3786143,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12859_0_0v (by simp) n12859_0_0t9
private theorem n12859_0_0j4 : SpanFeatureComponent (atomOwner ⟨12859,by decide⟩) 144 (⟨63887741,88473600,by decide,by decide⟩ : ℚ) (⟨3786143,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12859_valid endpointValue12860_valid endpointPass12859_4
private theorem n12859_0_0j10 : SpanFeatureComponent (atomOwner ⟨12859,by decide⟩) 144 (⟨63887741,88473600,by decide,by decide⟩ : ℚ) (⟨3786143,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12859_valid endpointValue12860_valid endpointPass12859_10
theorem atomReplay12859 : Numerics.SpanFeatureBounds (atomOwner ⟨12859,by decide⟩) (atomSpan ⟨12859,by decide⟩) (atomLeft ⟨12859,by decide⟩) (atomRight ⟨12859,by decide⟩) := by
  have hs : atomSpan ⟨12859,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12859,by decide⟩ = (⟨63887741,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12859,by decide⟩ = (⟨3786143,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12859_0_0j0
  · exact n12859_0_0j1
  · exact n12859_0_0j2
  · exact n12859_0_0j3
  · exact n12859_0_0j4
  · exact n12859_0_0j5
  · exact n12859_0_0j6
  · exact n12859_0_0j7
  · exact n12859_0_0j8
  · exact n12859_0_0j9
  · exact n12859_0_0j10
private theorem n12860_0_0j0 : SpanFeatureComponent (atomOwner ⟨12860,by decide⟩) 144 (⟨3786143,5242880,by decide,by decide⟩ : ℚ) (⟨998353,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12860_0_0v (by simp) n12860_0_0t0
private theorem n12860_0_0j1 : SpanFeatureComponent (atomOwner ⟨12860,by decide⟩) 144 (⟨3786143,5242880,by decide,by decide⟩ : ℚ) (⟨998353,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12860_0_0v (by simp) n12860_0_0t1
private theorem n12860_0_0j2 : SpanFeatureComponent (atomOwner ⟨12860,by decide⟩) 144 (⟨3786143,5242880,by decide,by decide⟩ : ℚ) (⟨998353,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12860_0_0v (by simp) n12860_0_0t2
private theorem n12860_0_0j3 : SpanFeatureComponent (atomOwner ⟨12860,by decide⟩) 144 (⟨3786143,5242880,by decide,by decide⟩ : ℚ) (⟨998353,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12860_0_0v (by simp) n12860_0_0t3
private theorem n12860_0_0j5 : SpanFeatureComponent (atomOwner ⟨12860,by decide⟩) 144 (⟨3786143,5242880,by decide,by decide⟩ : ℚ) (⟨998353,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12860_0_0v (by simp) n12860_0_0t5
private theorem n12860_0_0j6 : SpanFeatureComponent (atomOwner ⟨12860,by decide⟩) 144 (⟨3786143,5242880,by decide,by decide⟩ : ℚ) (⟨998353,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12860_0_0v (fun _ => activeSpan144) n12860_0_0t6
private theorem n12860_0_0j7 : SpanFeatureComponent (atomOwner ⟨12860,by decide⟩) 144 (⟨3786143,5242880,by decide,by decide⟩ : ℚ) (⟨998353,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12860_0_0v (by simp) n12860_0_0t7
private theorem n12860_0_0j8 : SpanFeatureComponent (atomOwner ⟨12860,by decide⟩) 144 (⟨3786143,5242880,by decide,by decide⟩ : ℚ) (⟨998353,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12860_0_0v (by simp) n12860_0_0t8
private theorem n12860_0_0j9 : SpanFeatureComponent (atomOwner ⟨12860,by decide⟩) 144 (⟨3786143,5242880,by decide,by decide⟩ : ℚ) (⟨998353,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12860_0_0v (by simp) n12860_0_0t9
private theorem n12860_0_0j4 : SpanFeatureComponent (atomOwner ⟨12860,by decide⟩) 144 (⟨3786143,5242880,by decide,by decide⟩ : ℚ) (⟨998353,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12860_valid endpointValue12861_valid endpointPass12860_4
private theorem n12860_0_0j10 : SpanFeatureComponent (atomOwner ⟨12860,by decide⟩) 144 (⟨3786143,5242880,by decide,by decide⟩ : ℚ) (⟨998353,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12860_valid endpointValue12861_valid endpointPass12860_10
theorem atomReplay12860 : Numerics.SpanFeatureBounds (atomOwner ⟨12860,by decide⟩) (atomSpan ⟨12860,by decide⟩) (atomLeft ⟨12860,by decide⟩) (atomRight ⟨12860,by decide⟩) := by
  have hs : atomSpan ⟨12860,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12860,by decide⟩ = (⟨3786143,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12860,by decide⟩ = (⟨998353,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12860_0_0j0
  · exact n12860_0_0j1
  · exact n12860_0_0j2
  · exact n12860_0_0j3
  · exact n12860_0_0j4
  · exact n12860_0_0j5
  · exact n12860_0_0j6
  · exact n12860_0_0j7
  · exact n12860_0_0j8
  · exact n12860_0_0j9
  · exact n12860_0_0j10
private theorem n12861_0_0j0 : SpanFeatureComponent (atomOwner ⟨12861,by decide⟩) 144 (⟨998353,1382400,by decide,by decide⟩ : ℚ) (⟨102236843,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12861_0_0v (by simp) n12861_0_0t0
private theorem n12861_0_0j1 : SpanFeatureComponent (atomOwner ⟨12861,by decide⟩) 144 (⟨998353,1382400,by decide,by decide⟩ : ℚ) (⟨102236843,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12861_0_0v (by simp) n12861_0_0t1
private theorem n12861_0_0j2 : SpanFeatureComponent (atomOwner ⟨12861,by decide⟩) 144 (⟨998353,1382400,by decide,by decide⟩ : ℚ) (⟨102236843,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12861_0_0v (by simp) n12861_0_0t2
private theorem n12861_0_0j3 : SpanFeatureComponent (atomOwner ⟨12861,by decide⟩) 144 (⟨998353,1382400,by decide,by decide⟩ : ℚ) (⟨102236843,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12861_0_0v (by simp) n12861_0_0t3
private theorem n12861_0_0j5 : SpanFeatureComponent (atomOwner ⟨12861,by decide⟩) 144 (⟨998353,1382400,by decide,by decide⟩ : ℚ) (⟨102236843,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12861_0_0v (by simp) n12861_0_0t5
private theorem n12861_0_0j6 : SpanFeatureComponent (atomOwner ⟨12861,by decide⟩) 144 (⟨998353,1382400,by decide,by decide⟩ : ℚ) (⟨102236843,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12861_0_0v (fun _ => activeSpan144) n12861_0_0t6
private theorem n12861_0_0j7 : SpanFeatureComponent (atomOwner ⟨12861,by decide⟩) 144 (⟨998353,1382400,by decide,by decide⟩ : ℚ) (⟨102236843,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12861_0_0v (by simp) n12861_0_0t7
private theorem n12861_0_0j8 : SpanFeatureComponent (atomOwner ⟨12861,by decide⟩) 144 (⟨998353,1382400,by decide,by decide⟩ : ℚ) (⟨102236843,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12861_0_0v (by simp) n12861_0_0t8
private theorem n12861_0_0j9 : SpanFeatureComponent (atomOwner ⟨12861,by decide⟩) 144 (⟨998353,1382400,by decide,by decide⟩ : ℚ) (⟨102236843,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12861_0_0v (by simp) n12861_0_0t9
private theorem n12861_0_0j4 : SpanFeatureComponent (atomOwner ⟨12861,by decide⟩) 144 (⟨998353,1382400,by decide,by decide⟩ : ℚ) (⟨102236843,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12861_valid endpointValue12862_valid endpointPass12861_4
private theorem n12861_0_0j10 : SpanFeatureComponent (atomOwner ⟨12861,by decide⟩) 144 (⟨998353,1382400,by decide,by decide⟩ : ℚ) (⟨102236843,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12861_valid endpointValue12862_valid endpointPass12861_10
theorem atomReplay12861 : Numerics.SpanFeatureBounds (atomOwner ⟨12861,by decide⟩) (atomSpan ⟨12861,by decide⟩) (atomLeft ⟨12861,by decide⟩) (atomRight ⟨12861,by decide⟩) := by
  have hs : atomSpan ⟨12861,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12861,by decide⟩ = (⟨998353,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12861,by decide⟩ = (⟨102236843,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12861_0_0j0
  · exact n12861_0_0j1
  · exact n12861_0_0j2
  · exact n12861_0_0j3
  · exact n12861_0_0j4
  · exact n12861_0_0j5
  · exact n12861_0_0j6
  · exact n12861_0_0j7
  · exact n12861_0_0j8
  · exact n12861_0_0j9
  · exact n12861_0_0j10
private theorem n12862_0_0j0 : SpanFeatureComponent (atomOwner ⟨12862,by decide⟩) 144 (⟨102236843,141557760,by decide,by decide⟩ : ℚ) (⟨2366721,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12862_0_0v (by simp) n12862_0_0t0
private theorem n12862_0_0j1 : SpanFeatureComponent (atomOwner ⟨12862,by decide⟩) 144 (⟨102236843,141557760,by decide,by decide⟩ : ℚ) (⟨2366721,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12862_0_0v (by simp) n12862_0_0t1
private theorem n12862_0_0j2 : SpanFeatureComponent (atomOwner ⟨12862,by decide⟩) 144 (⟨102236843,141557760,by decide,by decide⟩ : ℚ) (⟨2366721,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12862_0_0v (by simp) n12862_0_0t2
private theorem n12862_0_0j3 : SpanFeatureComponent (atomOwner ⟨12862,by decide⟩) 144 (⟨102236843,141557760,by decide,by decide⟩ : ℚ) (⟨2366721,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12862_0_0v (by simp) n12862_0_0t3
private theorem n12862_0_0j5 : SpanFeatureComponent (atomOwner ⟨12862,by decide⟩) 144 (⟨102236843,141557760,by decide,by decide⟩ : ℚ) (⟨2366721,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12862_0_0v (by simp) n12862_0_0t5
private theorem n12862_0_0j6 : SpanFeatureComponent (atomOwner ⟨12862,by decide⟩) 144 (⟨102236843,141557760,by decide,by decide⟩ : ℚ) (⟨2366721,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12862_0_0v (fun _ => activeSpan144) n12862_0_0t6
private theorem n12862_0_0j7 : SpanFeatureComponent (atomOwner ⟨12862,by decide⟩) 144 (⟨102236843,141557760,by decide,by decide⟩ : ℚ) (⟨2366721,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12862_0_0v (by simp) n12862_0_0t7
private theorem n12862_0_0j8 : SpanFeatureComponent (atomOwner ⟨12862,by decide⟩) 144 (⟨102236843,141557760,by decide,by decide⟩ : ℚ) (⟨2366721,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12862_0_0v (by simp) n12862_0_0t8
private theorem n12862_0_0j9 : SpanFeatureComponent (atomOwner ⟨12862,by decide⟩) 144 (⟨102236843,141557760,by decide,by decide⟩ : ℚ) (⟨2366721,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12862_0_0v (by simp) n12862_0_0t9
private theorem n12862_0_0j4 : SpanFeatureComponent (atomOwner ⟨12862,by decide⟩) 144 (⟨102236843,141557760,by decide,by decide⟩ : ℚ) (⟨2366721,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12862_valid endpointValue12863_valid endpointPass12862_4
private theorem n12862_0_0j10 : SpanFeatureComponent (atomOwner ⟨12862,by decide⟩) 144 (⟨102236843,141557760,by decide,by decide⟩ : ℚ) (⟨2366721,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12862_valid endpointValue12863_valid endpointPass12862_10
theorem atomReplay12862 : Numerics.SpanFeatureBounds (atomOwner ⟨12862,by decide⟩) (atomSpan ⟨12862,by decide⟩) (atomLeft ⟨12862,by decide⟩) (atomRight ⟨12862,by decide⟩) := by
  have hs : atomSpan ⟨12862,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12862,by decide⟩ = (⟨102236843,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12862,by decide⟩ = (⟨2366721,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12862_0_0j0
  · exact n12862_0_0j1
  · exact n12862_0_0j2
  · exact n12862_0_0j3
  · exact n12862_0_0j4
  · exact n12862_0_0j5
  · exact n12862_0_0j6
  · exact n12862_0_0j7
  · exact n12862_0_0j8
  · exact n12862_0_0j9
  · exact n12862_0_0j10
private theorem n12863_0_0j0 : SpanFeatureComponent (atomOwner ⟨12863,by decide⟩) 144 (⟨2366721,3276800,by decide,by decide⟩ : ℚ) (⟨511239293,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12863_0_0v (by simp) n12863_0_0t0
private theorem n12863_0_0j1 : SpanFeatureComponent (atomOwner ⟨12863,by decide⟩) 144 (⟨2366721,3276800,by decide,by decide⟩ : ℚ) (⟨511239293,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12863_0_0v (by simp) n12863_0_0t1
private theorem n12863_0_0j2 : SpanFeatureComponent (atomOwner ⟨12863,by decide⟩) 144 (⟨2366721,3276800,by decide,by decide⟩ : ℚ) (⟨511239293,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12863_0_0v (by simp) n12863_0_0t2
private theorem n12863_0_0j3 : SpanFeatureComponent (atomOwner ⟨12863,by decide⟩) 144 (⟨2366721,3276800,by decide,by decide⟩ : ℚ) (⟨511239293,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12863_0_0v (by simp) n12863_0_0t3
private theorem n12863_0_0j5 : SpanFeatureComponent (atomOwner ⟨12863,by decide⟩) 144 (⟨2366721,3276800,by decide,by decide⟩ : ℚ) (⟨511239293,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12863_0_0v (by simp) n12863_0_0t5
private theorem n12863_0_0j6 : SpanFeatureComponent (atomOwner ⟨12863,by decide⟩) 144 (⟨2366721,3276800,by decide,by decide⟩ : ℚ) (⟨511239293,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12863_0_0v (fun _ => activeSpan144) n12863_0_0t6
private theorem n12863_0_0j7 : SpanFeatureComponent (atomOwner ⟨12863,by decide⟩) 144 (⟨2366721,3276800,by decide,by decide⟩ : ℚ) (⟨511239293,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12863_0_0v (by simp) n12863_0_0t7
private theorem n12863_0_0j8 : SpanFeatureComponent (atomOwner ⟨12863,by decide⟩) 144 (⟨2366721,3276800,by decide,by decide⟩ : ℚ) (⟨511239293,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12863_0_0v (by simp) n12863_0_0t8
private theorem n12863_0_0j9 : SpanFeatureComponent (atomOwner ⟨12863,by decide⟩) 144 (⟨2366721,3276800,by decide,by decide⟩ : ℚ) (⟨511239293,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12863_0_0v (by simp) n12863_0_0t9
private theorem n12863_0_0j4 : SpanFeatureComponent (atomOwner ⟨12863,by decide⟩) 144 (⟨2366721,3276800,by decide,by decide⟩ : ℚ) (⟨511239293,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12863_valid endpointValue12864_valid endpointPass12863_4
private theorem n12863_0_0j10 : SpanFeatureComponent (atomOwner ⟨12863,by decide⟩) 144 (⟨2366721,3276800,by decide,by decide⟩ : ℚ) (⟨511239293,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12863_valid endpointValue12864_valid endpointPass12863_10
theorem atomReplay12863 : Numerics.SpanFeatureBounds (atomOwner ⟨12863,by decide⟩) (atomSpan ⟨12863,by decide⟩) (atomLeft ⟨12863,by decide⟩) (atomRight ⟨12863,by decide⟩) := by
  have hs : atomSpan ⟨12863,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12863,by decide⟩ = (⟨2366721,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12863,by decide⟩ = (⟨511239293,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12863_0_0j0
  · exact n12863_0_0j1
  · exact n12863_0_0j2
  · exact n12863_0_0j3
  · exact n12863_0_0j4
  · exact n12863_0_0j5
  · exact n12863_0_0j6
  · exact n12863_0_0j7
  · exact n12863_0_0j8
  · exact n12863_0_0j9
  · exact n12863_0_0j10

theorem replayPart401 : CoversIndices AtomReplayed 12832 12864 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12832 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12832
  · intro h
    exact atomReplay12833
  · intro h
    exact atomReplay12834
  · intro h
    exact atomReplay12835
  · intro h
    exact atomReplay12836
  · intro h
    exact atomReplay12837
  · intro h
    exact atomReplay12838
  · intro h
    exact atomReplay12839
  · intro h
    exact atomReplay12840
  · intro h
    exact atomReplay12841
  · intro h
    exact atomReplay12842
  · intro h
    exact atomReplay12843
  · intro h
    exact atomReplay12844
  · intro h
    exact atomReplay12845
  · intro h
    exact atomReplay12846
  · intro h
    exact atomReplay12847
  · intro h
    exact atomReplay12848
  · intro h
    exact atomReplay12849
  · intro h
    exact atomReplay12850
  · intro h
    exact atomReplay12851
  · intro h
    exact atomReplay12852
  · intro h
    exact atomReplay12853
  · intro h
    exact atomReplay12854
  · intro h
    exact atomReplay12855
  · intro h
    exact atomReplay12856
  · intro h
    exact atomReplay12857
  · intro h
    exact atomReplay12858
  · intro h
    exact atomReplay12859
  · intro h
    exact atomReplay12860
  · intro h
    exact atomReplay12861
  · intro h
    exact atomReplay12862
  · intro h
    exact atomReplay12863
end Frankl.CertificateFeature
