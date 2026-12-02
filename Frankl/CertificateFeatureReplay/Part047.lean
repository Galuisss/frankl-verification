import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part047
import Frankl.CertificateFeatureReplay.Part045
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1504_0_0j0 : SpanFeatureComponent (atomOwner ⟨1504,by decide⟩) 122 (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) (⟨2004763,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1504_0_0v (by simp) n1504_0_0t0
private theorem n1504_0_0j1 : SpanFeatureComponent (atomOwner ⟨1504,by decide⟩) 122 (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) (⟨2004763,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1504_0_0v (by simp) n1504_0_0t1
private theorem n1504_0_0j2 : SpanFeatureComponent (atomOwner ⟨1504,by decide⟩) 122 (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) (⟨2004763,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1504_0_0v (by simp) n1504_0_0t2
private theorem n1504_0_0j3 : SpanFeatureComponent (atomOwner ⟨1504,by decide⟩) 122 (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) (⟨2004763,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1504_0_0v (by simp) n1504_0_0t3
private theorem n1504_0_0j5 : SpanFeatureComponent (atomOwner ⟨1504,by decide⟩) 122 (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) (⟨2004763,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1504_0_0v (by simp) n1504_0_0t5
private theorem n1504_0_0j6 : SpanFeatureComponent (atomOwner ⟨1504,by decide⟩) 122 (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) (⟨2004763,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1504_0_0v (fun _ => activeSpan122) n1504_0_0t6
private theorem n1504_0_0j7 : SpanFeatureComponent (atomOwner ⟨1504,by decide⟩) 122 (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) (⟨2004763,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1504_0_0v (by simp) n1504_0_0t7
private theorem n1504_0_0j8 : SpanFeatureComponent (atomOwner ⟨1504,by decide⟩) 122 (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) (⟨2004763,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1504_0_0v (by simp) n1504_0_0t8
private theorem n1504_0_0j9 : SpanFeatureComponent (atomOwner ⟨1504,by decide⟩) 122 (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) (⟨2004763,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1504_0_0v (by simp) n1504_0_0t9
private theorem n1504_0_0j4 : SpanFeatureComponent (atomOwner ⟨1504,by decide⟩) 122 (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) (⟨2004763,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1504_valid endpointValue1505_valid endpointPass1504_4
private theorem n1504_0_0j10 : SpanFeatureComponent (atomOwner ⟨1504,by decide⟩) 122 (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) (⟨2004763,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1504_valid endpointValue1505_valid endpointPass1504_10
theorem atomReplay1504 : Numerics.SpanFeatureBounds (atomOwner ⟨1504,by decide⟩) (atomSpan ⟨1504,by decide⟩) (atomLeft ⟨1504,by decide⟩) (atomRight ⟨1504,by decide⟩) := by
  have hs : atomSpan ⟨1504,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1504,by decide⟩ = (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1504,by decide⟩ = (⟨2004763,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1504_0_0j0
  · exact n1504_0_0j1
  · exact n1504_0_0j2
  · exact n1504_0_0j3
  · exact n1504_0_0j4
  · exact n1504_0_0j5
  · exact n1504_0_0j6
  · exact n1504_0_0j7
  · exact n1504_0_0j8
  · exact n1504_0_0j9
  · exact n1504_0_0j10
private theorem n1505_0_0j0 : SpanFeatureComponent (atomOwner ⟨1505,by decide⟩) 122 (⟨2004763,3276800,by decide,by decide⟩ : ℚ) (⟨138573491,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1505_0_0v (by simp) n1505_0_0t0
private theorem n1505_0_0j1 : SpanFeatureComponent (atomOwner ⟨1505,by decide⟩) 122 (⟨2004763,3276800,by decide,by decide⟩ : ℚ) (⟨138573491,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1505_0_0v (by simp) n1505_0_0t1
private theorem n1505_0_0j2 : SpanFeatureComponent (atomOwner ⟨1505,by decide⟩) 122 (⟨2004763,3276800,by decide,by decide⟩ : ℚ) (⟨138573491,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1505_0_0v (by simp) n1505_0_0t2
private theorem n1505_0_0j3 : SpanFeatureComponent (atomOwner ⟨1505,by decide⟩) 122 (⟨2004763,3276800,by decide,by decide⟩ : ℚ) (⟨138573491,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1505_0_0v (by simp) n1505_0_0t3
private theorem n1505_0_0j5 : SpanFeatureComponent (atomOwner ⟨1505,by decide⟩) 122 (⟨2004763,3276800,by decide,by decide⟩ : ℚ) (⟨138573491,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1505_0_0v (by simp) n1505_0_0t5
private theorem n1505_0_0j6 : SpanFeatureComponent (atomOwner ⟨1505,by decide⟩) 122 (⟨2004763,3276800,by decide,by decide⟩ : ℚ) (⟨138573491,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1505_0_0v (fun _ => activeSpan122) n1505_0_0t6
private theorem n1505_0_0j7 : SpanFeatureComponent (atomOwner ⟨1505,by decide⟩) 122 (⟨2004763,3276800,by decide,by decide⟩ : ℚ) (⟨138573491,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1505_0_0v (by simp) n1505_0_0t7
private theorem n1505_0_0j8 : SpanFeatureComponent (atomOwner ⟨1505,by decide⟩) 122 (⟨2004763,3276800,by decide,by decide⟩ : ℚ) (⟨138573491,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1505_0_0v (by simp) n1505_0_0t8
private theorem n1505_0_0j9 : SpanFeatureComponent (atomOwner ⟨1505,by decide⟩) 122 (⟨2004763,3276800,by decide,by decide⟩ : ℚ) (⟨138573491,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1505_0_0v (by simp) n1505_0_0t9
private theorem n1505_0_0j4 : SpanFeatureComponent (atomOwner ⟨1505,by decide⟩) 122 (⟨2004763,3276800,by decide,by decide⟩ : ℚ) (⟨138573491,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1505_valid endpointValue1506_valid endpointPass1505_4
private theorem n1505_0_0j10 : SpanFeatureComponent (atomOwner ⟨1505,by decide⟩) 122 (⟨2004763,3276800,by decide,by decide⟩ : ℚ) (⟨138573491,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1505_valid endpointValue1506_valid endpointPass1505_10
theorem atomReplay1505 : Numerics.SpanFeatureBounds (atomOwner ⟨1505,by decide⟩) (atomSpan ⟨1505,by decide⟩) (atomLeft ⟨1505,by decide⟩) (atomRight ⟨1505,by decide⟩) := by
  have hs : atomSpan ⟨1505,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1505,by decide⟩ = (⟨2004763,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1505,by decide⟩ = (⟨138573491,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1505_0_0j0
  · exact n1505_0_0j1
  · exact n1505_0_0j2
  · exact n1505_0_0j3
  · exact n1505_0_0j4
  · exact n1505_0_0j5
  · exact n1505_0_0j6
  · exact n1505_0_0j7
  · exact n1505_0_0j8
  · exact n1505_0_0j9
  · exact n1505_0_0j10
private theorem n1506_0_0j0 : SpanFeatureComponent (atomOwner ⟨1506,by decide⟩) 122 (⟨138573491,226492416,by decide,by decide⟩ : ℚ) (⟨433055537,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1506_0_0v (by simp) n1506_0_0t0
private theorem n1506_0_0j1 : SpanFeatureComponent (atomOwner ⟨1506,by decide⟩) 122 (⟨138573491,226492416,by decide,by decide⟩ : ℚ) (⟨433055537,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1506_0_0v (by simp) n1506_0_0t1
private theorem n1506_0_0j2 : SpanFeatureComponent (atomOwner ⟨1506,by decide⟩) 122 (⟨138573491,226492416,by decide,by decide⟩ : ℚ) (⟨433055537,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1506_0_0v (by simp) n1506_0_0t2
private theorem n1506_0_0j3 : SpanFeatureComponent (atomOwner ⟨1506,by decide⟩) 122 (⟨138573491,226492416,by decide,by decide⟩ : ℚ) (⟨433055537,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1506_0_0v (by simp) n1506_0_0t3
private theorem n1506_0_0j5 : SpanFeatureComponent (atomOwner ⟨1506,by decide⟩) 122 (⟨138573491,226492416,by decide,by decide⟩ : ℚ) (⟨433055537,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1506_0_0v (by simp) n1506_0_0t5
private theorem n1506_0_0j6 : SpanFeatureComponent (atomOwner ⟨1506,by decide⟩) 122 (⟨138573491,226492416,by decide,by decide⟩ : ℚ) (⟨433055537,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1506_0_0v (fun _ => activeSpan122) n1506_0_0t6
private theorem n1506_0_0j7 : SpanFeatureComponent (atomOwner ⟨1506,by decide⟩) 122 (⟨138573491,226492416,by decide,by decide⟩ : ℚ) (⟨433055537,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1506_0_0v (by simp) n1506_0_0t7
private theorem n1506_0_0j8 : SpanFeatureComponent (atomOwner ⟨1506,by decide⟩) 122 (⟨138573491,226492416,by decide,by decide⟩ : ℚ) (⟨433055537,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1506_0_0v (by simp) n1506_0_0t8
private theorem n1506_0_0j9 : SpanFeatureComponent (atomOwner ⟨1506,by decide⟩) 122 (⟨138573491,226492416,by decide,by decide⟩ : ℚ) (⟨433055537,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1506_0_0v (by simp) n1506_0_0t9
private theorem n1506_0_0j4 : SpanFeatureComponent (atomOwner ⟨1506,by decide⟩) 122 (⟨138573491,226492416,by decide,by decide⟩ : ℚ) (⟨433055537,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1506_valid endpointValue1507_valid endpointPass1506_4
private theorem n1506_0_0j10 : SpanFeatureComponent (atomOwner ⟨1506,by decide⟩) 122 (⟨138573491,226492416,by decide,by decide⟩ : ℚ) (⟨433055537,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1506_valid endpointValue1507_valid endpointPass1506_10
theorem atomReplay1506 : Numerics.SpanFeatureBounds (atomOwner ⟨1506,by decide⟩) (atomSpan ⟨1506,by decide⟩) (atomLeft ⟨1506,by decide⟩) (atomRight ⟨1506,by decide⟩) := by
  have hs : atomSpan ⟨1506,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1506,by decide⟩ = (⟨138573491,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1506,by decide⟩ = (⟨433055537,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1506_0_0j0
  · exact n1506_0_0j1
  · exact n1506_0_0j2
  · exact n1506_0_0j3
  · exact n1506_0_0j4
  · exact n1506_0_0j5
  · exact n1506_0_0j6
  · exact n1506_0_0j7
  · exact n1506_0_0j8
  · exact n1506_0_0j9
  · exact n1506_0_0j10
private theorem n1507_0_0j0 : SpanFeatureComponent (atomOwner ⟨1507,by decide⟩) 122 (⟨433055537,707788800,by decide,by decide⟩ : ℚ) (⟨128316723,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1507_0_0v (by simp) n1507_0_0t0
private theorem n1507_0_0j1 : SpanFeatureComponent (atomOwner ⟨1507,by decide⟩) 122 (⟨433055537,707788800,by decide,by decide⟩ : ℚ) (⟨128316723,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1507_0_0v (by simp) n1507_0_0t1
private theorem n1507_0_0j2 : SpanFeatureComponent (atomOwner ⟨1507,by decide⟩) 122 (⟨433055537,707788800,by decide,by decide⟩ : ℚ) (⟨128316723,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1507_0_0v (by simp) n1507_0_0t2
private theorem n1507_0_0j3 : SpanFeatureComponent (atomOwner ⟨1507,by decide⟩) 122 (⟨433055537,707788800,by decide,by decide⟩ : ℚ) (⟨128316723,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1507_0_0v (by simp) n1507_0_0t3
private theorem n1507_0_0j5 : SpanFeatureComponent (atomOwner ⟨1507,by decide⟩) 122 (⟨433055537,707788800,by decide,by decide⟩ : ℚ) (⟨128316723,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1507_0_0v (by simp) n1507_0_0t5
private theorem n1507_0_0j6 : SpanFeatureComponent (atomOwner ⟨1507,by decide⟩) 122 (⟨433055537,707788800,by decide,by decide⟩ : ℚ) (⟨128316723,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1507_0_0v (fun _ => activeSpan122) n1507_0_0t6
private theorem n1507_0_0j7 : SpanFeatureComponent (atomOwner ⟨1507,by decide⟩) 122 (⟨433055537,707788800,by decide,by decide⟩ : ℚ) (⟨128316723,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1507_0_0v (by simp) n1507_0_0t7
private theorem n1507_0_0j8 : SpanFeatureComponent (atomOwner ⟨1507,by decide⟩) 122 (⟨433055537,707788800,by decide,by decide⟩ : ℚ) (⟨128316723,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1507_0_0v (by simp) n1507_0_0t8
private theorem n1507_0_0j9 : SpanFeatureComponent (atomOwner ⟨1507,by decide⟩) 122 (⟨433055537,707788800,by decide,by decide⟩ : ℚ) (⟨128316723,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1507_0_0v (by simp) n1507_0_0t9
private theorem n1507_0_0j4 : SpanFeatureComponent (atomOwner ⟨1507,by decide⟩) 122 (⟨433055537,707788800,by decide,by decide⟩ : ℚ) (⟨128316723,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1507_valid endpointValue1508_valid endpointPass1507_4
private theorem n1507_0_0j10 : SpanFeatureComponent (atomOwner ⟨1507,by decide⟩) 122 (⟨433055537,707788800,by decide,by decide⟩ : ℚ) (⟨128316723,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1507_valid endpointValue1508_valid endpointPass1507_10
theorem atomReplay1507 : Numerics.SpanFeatureBounds (atomOwner ⟨1507,by decide⟩) (atomSpan ⟨1507,by decide⟩) (atomLeft ⟨1507,by decide⟩) (atomRight ⟨1507,by decide⟩) := by
  have hs : atomSpan ⟨1507,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1507,by decide⟩ = (⟨433055537,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1507,by decide⟩ = (⟨128316723,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1507_0_0j0
  · exact n1507_0_0j1
  · exact n1507_0_0j2
  · exact n1507_0_0j3
  · exact n1507_0_0j4
  · exact n1507_0_0j5
  · exact n1507_0_0j6
  · exact n1507_0_0j7
  · exact n1507_0_0j8
  · exact n1507_0_0j9
  · exact n1507_0_0j10
private theorem n1508_0_0j0 : SpanFeatureComponent (atomOwner ⟨1508,by decide⟩) 122 (⟨128316723,209715200,by decide,by decide⟩ : ℚ) (⟨105733,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1508_0_0v (by simp) n1508_0_0t0
private theorem n1508_0_0j1 : SpanFeatureComponent (atomOwner ⟨1508,by decide⟩) 122 (⟨128316723,209715200,by decide,by decide⟩ : ℚ) (⟨105733,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1508_0_0v (by simp) n1508_0_0t1
private theorem n1508_0_0j2 : SpanFeatureComponent (atomOwner ⟨1508,by decide⟩) 122 (⟨128316723,209715200,by decide,by decide⟩ : ℚ) (⟨105733,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1508_0_0v (by simp) n1508_0_0t2
private theorem n1508_0_0j3 : SpanFeatureComponent (atomOwner ⟨1508,by decide⟩) 122 (⟨128316723,209715200,by decide,by decide⟩ : ℚ) (⟨105733,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1508_0_0v (by simp) n1508_0_0t3
private theorem n1508_0_0j5 : SpanFeatureComponent (atomOwner ⟨1508,by decide⟩) 122 (⟨128316723,209715200,by decide,by decide⟩ : ℚ) (⟨105733,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1508_0_0v (by simp) n1508_0_0t5
private theorem n1508_0_0j6 : SpanFeatureComponent (atomOwner ⟨1508,by decide⟩) 122 (⟨128316723,209715200,by decide,by decide⟩ : ℚ) (⟨105733,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1508_0_0v (fun _ => activeSpan122) n1508_0_0t6
private theorem n1508_0_0j7 : SpanFeatureComponent (atomOwner ⟨1508,by decide⟩) 122 (⟨128316723,209715200,by decide,by decide⟩ : ℚ) (⟨105733,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1508_0_0v (by simp) n1508_0_0t7
private theorem n1508_0_0j8 : SpanFeatureComponent (atomOwner ⟨1508,by decide⟩) 122 (⟨128316723,209715200,by decide,by decide⟩ : ℚ) (⟨105733,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1508_0_0v (by simp) n1508_0_0t8
private theorem n1508_0_0j9 : SpanFeatureComponent (atomOwner ⟨1508,by decide⟩) 122 (⟨128316723,209715200,by decide,by decide⟩ : ℚ) (⟨105733,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1508_0_0v (by simp) n1508_0_0t9
private theorem n1508_0_0j4 : SpanFeatureComponent (atomOwner ⟨1508,by decide⟩) 122 (⟨128316723,209715200,by decide,by decide⟩ : ℚ) (⟨105733,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1508_valid endpointValue1509_valid endpointPass1508_4
private theorem n1508_0_0j10 : SpanFeatureComponent (atomOwner ⟨1508,by decide⟩) 122 (⟨128316723,209715200,by decide,by decide⟩ : ℚ) (⟨105733,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1508_valid endpointValue1509_valid endpointPass1508_10
theorem atomReplay1508 : Numerics.SpanFeatureBounds (atomOwner ⟨1508,by decide⟩) (atomSpan ⟨1508,by decide⟩) (atomLeft ⟨1508,by decide⟩) (atomRight ⟨1508,by decide⟩) := by
  have hs : atomSpan ⟨1508,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1508,by decide⟩ = (⟨128316723,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1508,by decide⟩ = (⟨105733,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1508_0_0j0
  · exact n1508_0_0j1
  · exact n1508_0_0j2
  · exact n1508_0_0j3
  · exact n1508_0_0j4
  · exact n1508_0_0j5
  · exact n1508_0_0j6
  · exact n1508_0_0j7
  · exact n1508_0_0j8
  · exact n1508_0_0j9
  · exact n1508_0_0j10
private theorem n1509_0_0j0 : SpanFeatureComponent (atomOwner ⟨1509,by decide⟩) 122 (⟨105733,172800,by decide,by decide⟩ : ℚ) (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1509_0_0v (by simp) n1509_0_0t0
private theorem n1509_0_0j1 : SpanFeatureComponent (atomOwner ⟨1509,by decide⟩) 122 (⟨105733,172800,by decide,by decide⟩ : ℚ) (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1509_0_0v (by simp) n1509_0_0t1
private theorem n1509_0_0j2 : SpanFeatureComponent (atomOwner ⟨1509,by decide⟩) 122 (⟨105733,172800,by decide,by decide⟩ : ℚ) (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1509_0_0v (by simp) n1509_0_0t2
private theorem n1509_0_0j3 : SpanFeatureComponent (atomOwner ⟨1509,by decide⟩) 122 (⟨105733,172800,by decide,by decide⟩ : ℚ) (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1509_0_0v (by simp) n1509_0_0t3
private theorem n1509_0_0j5 : SpanFeatureComponent (atomOwner ⟨1509,by decide⟩) 122 (⟨105733,172800,by decide,by decide⟩ : ℚ) (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1509_0_0v (by simp) n1509_0_0t5
private theorem n1509_0_0j6 : SpanFeatureComponent (atomOwner ⟨1509,by decide⟩) 122 (⟨105733,172800,by decide,by decide⟩ : ℚ) (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1509_0_0v (fun _ => activeSpan122) n1509_0_0t6
private theorem n1509_0_0j7 : SpanFeatureComponent (atomOwner ⟨1509,by decide⟩) 122 (⟨105733,172800,by decide,by decide⟩ : ℚ) (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1509_0_0v (by simp) n1509_0_0t7
private theorem n1509_0_0j8 : SpanFeatureComponent (atomOwner ⟨1509,by decide⟩) 122 (⟨105733,172800,by decide,by decide⟩ : ℚ) (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1509_0_0v (by simp) n1509_0_0t8
private theorem n1509_0_0j9 : SpanFeatureComponent (atomOwner ⟨1509,by decide⟩) 122 (⟨105733,172800,by decide,by decide⟩ : ℚ) (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1509_0_0v (by simp) n1509_0_0t9
private theorem n1509_0_0j4 : SpanFeatureComponent (atomOwner ⟨1509,by decide⟩) 122 (⟨105733,172800,by decide,by decide⟩ : ℚ) (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1509_valid endpointValue1510_valid endpointPass1509_4
private theorem n1509_0_0j10 : SpanFeatureComponent (atomOwner ⟨1509,by decide⟩) 122 (⟨105733,172800,by decide,by decide⟩ : ℚ) (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1509_valid endpointValue1510_valid endpointPass1509_10
theorem atomReplay1509 : Numerics.SpanFeatureBounds (atomOwner ⟨1509,by decide⟩) (atomSpan ⟨1509,by decide⟩) (atomLeft ⟨1509,by decide⟩) (atomRight ⟨1509,by decide⟩) := by
  have hs : atomSpan ⟨1509,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1509,by decide⟩ = (⟨105733,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1509,by decide⟩ = (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1509_0_0j0
  · exact n1509_0_0j1
  · exact n1509_0_0j2
  · exact n1509_0_0j3
  · exact n1509_0_0j4
  · exact n1509_0_0j5
  · exact n1509_0_0j6
  · exact n1509_0_0j7
  · exact n1509_0_0j8
  · exact n1509_0_0j9
  · exact n1509_0_0j10
private theorem n1510_0_0j0 : SpanFeatureComponent (atomOwner ⟨1510,by decide⟩) 122 (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) (⟨3208217,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1510_0_0v (by simp) n1510_0_0t0
private theorem n1510_0_0j1 : SpanFeatureComponent (atomOwner ⟨1510,by decide⟩) 122 (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) (⟨3208217,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1510_0_0v (by simp) n1510_0_0t1
private theorem n1510_0_0j2 : SpanFeatureComponent (atomOwner ⟨1510,by decide⟩) 122 (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) (⟨3208217,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1510_0_0v (by simp) n1510_0_0t2
private theorem n1510_0_0j3 : SpanFeatureComponent (atomOwner ⟨1510,by decide⟩) 122 (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) (⟨3208217,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1510_0_0v (by simp) n1510_0_0t3
private theorem n1510_0_0j5 : SpanFeatureComponent (atomOwner ⟨1510,by decide⟩) 122 (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) (⟨3208217,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1510_0_0v (by simp) n1510_0_0t5
private theorem n1510_0_0j6 : SpanFeatureComponent (atomOwner ⟨1510,by decide⟩) 122 (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) (⟨3208217,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1510_0_0v (fun _ => activeSpan122) n1510_0_0t6
private theorem n1510_0_0j7 : SpanFeatureComponent (atomOwner ⟨1510,by decide⟩) 122 (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) (⟨3208217,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1510_0_0v (by simp) n1510_0_0t7
private theorem n1510_0_0j8 : SpanFeatureComponent (atomOwner ⟨1510,by decide⟩) 122 (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) (⟨3208217,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1510_0_0v (by simp) n1510_0_0t8
private theorem n1510_0_0j9 : SpanFeatureComponent (atomOwner ⟨1510,by decide⟩) 122 (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) (⟨3208217,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1510_0_0v (by simp) n1510_0_0t9
private theorem n1510_0_0j4 : SpanFeatureComponent (atomOwner ⟨1510,by decide⟩) 122 (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) (⟨3208217,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1510_valid endpointValue1511_valid endpointPass1510_4
private theorem n1510_0_0j10 : SpanFeatureComponent (atomOwner ⟨1510,by decide⟩) 122 (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) (⟨3208217,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1510_valid endpointValue1511_valid endpointPass1510_10
theorem atomReplay1510 : Numerics.SpanFeatureBounds (atomOwner ⟨1510,by decide⟩) (atomSpan ⟨1510,by decide⟩) (atomLeft ⟨1510,by decide⟩) (atomRight ⟨1510,by decide⟩) := by
  have hs : atomSpan ⟨1510,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1510,by decide⟩ = (⟨3464766559,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1510,by decide⟩ = (⟨3208217,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1510_0_0j0
  · exact n1510_0_0j1
  · exact n1510_0_0j2
  · exact n1510_0_0j3
  · exact n1510_0_0j4
  · exact n1510_0_0j5
  · exact n1510_0_0j6
  · exact n1510_0_0j7
  · exact n1510_0_0j8
  · exact n1510_0_0j9
  · exact n1510_0_0j10
private theorem n1511_0_0j0 : SpanFeatureComponent (atomOwner ⟨1511,by decide⟩) 122 (⟨3208217,5242880,by decide,by decide⟩ : ℚ) (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1511_0_0v (by simp) n1511_0_0t0
private theorem n1511_0_0j1 : SpanFeatureComponent (atomOwner ⟨1511,by decide⟩) 122 (⟨3208217,5242880,by decide,by decide⟩ : ℚ) (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1511_0_0v (by simp) n1511_0_0t1
private theorem n1511_0_0j2 : SpanFeatureComponent (atomOwner ⟨1511,by decide⟩) 122 (⟨3208217,5242880,by decide,by decide⟩ : ℚ) (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1511_0_0v (by simp) n1511_0_0t2
private theorem n1511_0_0j3 : SpanFeatureComponent (atomOwner ⟨1511,by decide⟩) 122 (⟨3208217,5242880,by decide,by decide⟩ : ℚ) (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1511_0_0v (by simp) n1511_0_0t3
private theorem n1511_0_0j5 : SpanFeatureComponent (atomOwner ⟨1511,by decide⟩) 122 (⟨3208217,5242880,by decide,by decide⟩ : ℚ) (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1511_0_0v (by simp) n1511_0_0t5
private theorem n1511_0_0j6 : SpanFeatureComponent (atomOwner ⟨1511,by decide⟩) 122 (⟨3208217,5242880,by decide,by decide⟩ : ℚ) (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1511_0_0v (fun _ => activeSpan122) n1511_0_0t6
private theorem n1511_0_0j7 : SpanFeatureComponent (atomOwner ⟨1511,by decide⟩) 122 (⟨3208217,5242880,by decide,by decide⟩ : ℚ) (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1511_0_0v (by simp) n1511_0_0t7
private theorem n1511_0_0j8 : SpanFeatureComponent (atomOwner ⟨1511,by decide⟩) 122 (⟨3208217,5242880,by decide,by decide⟩ : ℚ) (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1511_0_0v (by simp) n1511_0_0t8
private theorem n1511_0_0j9 : SpanFeatureComponent (atomOwner ⟨1511,by decide⟩) 122 (⟨3208217,5242880,by decide,by decide⟩ : ℚ) (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1511_0_0v (by simp) n1511_0_0t9
private theorem n1511_0_0j4 : SpanFeatureComponent (atomOwner ⟨1511,by decide⟩) 122 (⟨3208217,5242880,by decide,by decide⟩ : ℚ) (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1511_valid endpointValue1512_valid endpointPass1511_4
private theorem n1511_0_0j10 : SpanFeatureComponent (atomOwner ⟨1511,by decide⟩) 122 (⟨3208217,5242880,by decide,by decide⟩ : ℚ) (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1511_valid endpointValue1512_valid endpointPass1511_10
theorem atomReplay1511 : Numerics.SpanFeatureBounds (atomOwner ⟨1511,by decide⟩) (atomSpan ⟨1511,by decide⟩) (atomLeft ⟨1511,by decide⟩) (atomRight ⟨1511,by decide⟩) := by
  have hs : atomSpan ⟨1511,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1511,by decide⟩ = (⟨3208217,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1511,by decide⟩ = (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1511_0_0j0
  · exact n1511_0_0j1
  · exact n1511_0_0j2
  · exact n1511_0_0j3
  · exact n1511_0_0j4
  · exact n1511_0_0j5
  · exact n1511_0_0j6
  · exact n1511_0_0j7
  · exact n1511_0_0j8
  · exact n1511_0_0j9
  · exact n1511_0_0j10
private theorem n1512_0_0j0 : SpanFeatureComponent (atomOwner ⟨1512,by decide⟩) 122 (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) (⟨54142039,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1512_0_0v (by simp) n1512_0_0t0
private theorem n1512_0_0j1 : SpanFeatureComponent (atomOwner ⟨1512,by decide⟩) 122 (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) (⟨54142039,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1512_0_0v (by simp) n1512_0_0t1
private theorem n1512_0_0j2 : SpanFeatureComponent (atomOwner ⟨1512,by decide⟩) 122 (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) (⟨54142039,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1512_0_0v (by simp) n1512_0_0t2
private theorem n1512_0_0j3 : SpanFeatureComponent (atomOwner ⟨1512,by decide⟩) 122 (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) (⟨54142039,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1512_0_0v (by simp) n1512_0_0t3
private theorem n1512_0_0j5 : SpanFeatureComponent (atomOwner ⟨1512,by decide⟩) 122 (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) (⟨54142039,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1512_0_0v (by simp) n1512_0_0t5
private theorem n1512_0_0j6 : SpanFeatureComponent (atomOwner ⟨1512,by decide⟩) 122 (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) (⟨54142039,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1512_0_0v (fun _ => activeSpan122) n1512_0_0t6
private theorem n1512_0_0j7 : SpanFeatureComponent (atomOwner ⟨1512,by decide⟩) 122 (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) (⟨54142039,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1512_0_0v (by simp) n1512_0_0t7
private theorem n1512_0_0j8 : SpanFeatureComponent (atomOwner ⟨1512,by decide⟩) 122 (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) (⟨54142039,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1512_0_0v (by simp) n1512_0_0t8
private theorem n1512_0_0j9 : SpanFeatureComponent (atomOwner ⟨1512,by decide⟩) 122 (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) (⟨54142039,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1512_0_0v (by simp) n1512_0_0t9
private theorem n1512_0_0j4 : SpanFeatureComponent (atomOwner ⟨1512,by decide⟩) 122 (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) (⟨54142039,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1512_valid endpointValue1513_valid endpointPass1512_4
private theorem n1512_0_0j10 : SpanFeatureComponent (atomOwner ⟨1512,by decide⟩) 122 (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) (⟨54142039,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1512_valid endpointValue1513_valid endpointPass1512_10
theorem atomReplay1512 : Numerics.SpanFeatureBounds (atomOwner ⟨1512,by decide⟩) (atomSpan ⟨1512,by decide⟩) (atomLeft ⟨1512,by decide⟩) (atomRight ⟨1512,by decide⟩) := by
  have hs : atomSpan ⟨1512,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1512,by decide⟩ = (⟨3464982341,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1512,by decide⟩ = (⟨54142039,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1512_0_0j0
  · exact n1512_0_0j1
  · exact n1512_0_0j2
  · exact n1512_0_0j3
  · exact n1512_0_0j4
  · exact n1512_0_0j5
  · exact n1512_0_0j6
  · exact n1512_0_0j7
  · exact n1512_0_0j8
  · exact n1512_0_0j9
  · exact n1512_0_0j10
private theorem n1513_0_0j0 : SpanFeatureComponent (atomOwner ⟨1513,by decide⟩) 122 (⟨54142039,88473600,by decide,by decide⟩ : ℚ) (⟨128340697,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1513_0_0v (by simp) n1513_0_0t0
private theorem n1513_0_0j1 : SpanFeatureComponent (atomOwner ⟨1513,by decide⟩) 122 (⟨54142039,88473600,by decide,by decide⟩ : ℚ) (⟨128340697,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1513_0_0v (by simp) n1513_0_0t1
private theorem n1513_0_0j2 : SpanFeatureComponent (atomOwner ⟨1513,by decide⟩) 122 (⟨54142039,88473600,by decide,by decide⟩ : ℚ) (⟨128340697,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1513_0_0v (by simp) n1513_0_0t2
private theorem n1513_0_0j3 : SpanFeatureComponent (atomOwner ⟨1513,by decide⟩) 122 (⟨54142039,88473600,by decide,by decide⟩ : ℚ) (⟨128340697,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1513_0_0v (by simp) n1513_0_0t3
private theorem n1513_0_0j5 : SpanFeatureComponent (atomOwner ⟨1513,by decide⟩) 122 (⟨54142039,88473600,by decide,by decide⟩ : ℚ) (⟨128340697,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1513_0_0v (by simp) n1513_0_0t5
private theorem n1513_0_0j6 : SpanFeatureComponent (atomOwner ⟨1513,by decide⟩) 122 (⟨54142039,88473600,by decide,by decide⟩ : ℚ) (⟨128340697,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1513_0_0v (fun _ => activeSpan122) n1513_0_0t6
private theorem n1513_0_0j7 : SpanFeatureComponent (atomOwner ⟨1513,by decide⟩) 122 (⟨54142039,88473600,by decide,by decide⟩ : ℚ) (⟨128340697,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1513_0_0v (by simp) n1513_0_0t7
private theorem n1513_0_0j8 : SpanFeatureComponent (atomOwner ⟨1513,by decide⟩) 122 (⟨54142039,88473600,by decide,by decide⟩ : ℚ) (⟨128340697,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1513_0_0v (by simp) n1513_0_0t8
private theorem n1513_0_0j9 : SpanFeatureComponent (atomOwner ⟨1513,by decide⟩) 122 (⟨54142039,88473600,by decide,by decide⟩ : ℚ) (⟨128340697,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1513_0_0v (by simp) n1513_0_0t9
private theorem n1513_0_0j4 : SpanFeatureComponent (atomOwner ⟨1513,by decide⟩) 122 (⟨54142039,88473600,by decide,by decide⟩ : ℚ) (⟨128340697,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1513_valid endpointValue1514_valid endpointPass1513_4
private theorem n1513_0_0j10 : SpanFeatureComponent (atomOwner ⟨1513,by decide⟩) 122 (⟨54142039,88473600,by decide,by decide⟩ : ℚ) (⟨128340697,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1513_valid endpointValue1514_valid endpointPass1513_10
theorem atomReplay1513 : Numerics.SpanFeatureBounds (atomOwner ⟨1513,by decide⟩) (atomSpan ⟨1513,by decide⟩) (atomLeft ⟨1513,by decide⟩) (atomRight ⟨1513,by decide⟩) := by
  have hs : atomSpan ⟨1513,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1513,by decide⟩ = (⟨54142039,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1513,by decide⟩ = (⟨128340697,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1513_0_0j0
  · exact n1513_0_0j1
  · exact n1513_0_0j2
  · exact n1513_0_0j3
  · exact n1513_0_0j4
  · exact n1513_0_0j5
  · exact n1513_0_0j6
  · exact n1513_0_0j7
  · exact n1513_0_0j8
  · exact n1513_0_0j9
  · exact n1513_0_0j10
private theorem n1514_0_0j0 : SpanFeatureComponent (atomOwner ⟨1514,by decide⟩) 122 (⟨128340697,209715200,by decide,by decide⟩ : ℚ) (⟨433163413,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1514_0_0v (by simp) n1514_0_0t0
private theorem n1514_0_0j1 : SpanFeatureComponent (atomOwner ⟨1514,by decide⟩) 122 (⟨128340697,209715200,by decide,by decide⟩ : ℚ) (⟨433163413,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1514_0_0v (by simp) n1514_0_0t1
private theorem n1514_0_0j2 : SpanFeatureComponent (atomOwner ⟨1514,by decide⟩) 122 (⟨128340697,209715200,by decide,by decide⟩ : ℚ) (⟨433163413,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1514_0_0v (by simp) n1514_0_0t2
private theorem n1514_0_0j3 : SpanFeatureComponent (atomOwner ⟨1514,by decide⟩) 122 (⟨128340697,209715200,by decide,by decide⟩ : ℚ) (⟨433163413,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1514_0_0v (by simp) n1514_0_0t3
private theorem n1514_0_0j5 : SpanFeatureComponent (atomOwner ⟨1514,by decide⟩) 122 (⟨128340697,209715200,by decide,by decide⟩ : ℚ) (⟨433163413,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1514_0_0v (by simp) n1514_0_0t5
private theorem n1514_0_0j6 : SpanFeatureComponent (atomOwner ⟨1514,by decide⟩) 122 (⟨128340697,209715200,by decide,by decide⟩ : ℚ) (⟨433163413,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1514_0_0v (fun _ => activeSpan122) n1514_0_0t6
private theorem n1514_0_0j7 : SpanFeatureComponent (atomOwner ⟨1514,by decide⟩) 122 (⟨128340697,209715200,by decide,by decide⟩ : ℚ) (⟨433163413,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1514_0_0v (by simp) n1514_0_0t7
private theorem n1514_0_0j8 : SpanFeatureComponent (atomOwner ⟨1514,by decide⟩) 122 (⟨128340697,209715200,by decide,by decide⟩ : ℚ) (⟨433163413,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1514_0_0v (by simp) n1514_0_0t8
private theorem n1514_0_0j9 : SpanFeatureComponent (atomOwner ⟨1514,by decide⟩) 122 (⟨128340697,209715200,by decide,by decide⟩ : ℚ) (⟨433163413,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1514_0_0v (by simp) n1514_0_0t9
private theorem n1514_0_0j4 : SpanFeatureComponent (atomOwner ⟨1514,by decide⟩) 122 (⟨128340697,209715200,by decide,by decide⟩ : ℚ) (⟨433163413,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1514_valid endpointValue1515_valid endpointPass1514_4
private theorem n1514_0_0j10 : SpanFeatureComponent (atomOwner ⟨1514,by decide⟩) 122 (⟨128340697,209715200,by decide,by decide⟩ : ℚ) (⟨433163413,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1514_valid endpointValue1515_valid endpointPass1514_10
theorem atomReplay1514 : Numerics.SpanFeatureBounds (atomOwner ⟨1514,by decide⟩) (atomSpan ⟨1514,by decide⟩) (atomLeft ⟨1514,by decide⟩) (atomRight ⟨1514,by decide⟩) := by
  have hs : atomSpan ⟨1514,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1514,by decide⟩ = (⟨128340697,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1514,by decide⟩ = (⟨433163413,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1514_0_0j0
  · exact n1514_0_0j1
  · exact n1514_0_0j2
  · exact n1514_0_0j3
  · exact n1514_0_0j4
  · exact n1514_0_0j5
  · exact n1514_0_0j6
  · exact n1514_0_0j7
  · exact n1514_0_0j8
  · exact n1514_0_0j9
  · exact n1514_0_0j10
private theorem n1515_0_0j0 : SpanFeatureComponent (atomOwner ⟨1515,by decide⟩) 122 (⟨433163413,707788800,by decide,by decide⟩ : ℚ) (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1515_0_0v (by simp) n1515_0_0t0
private theorem n1515_0_0j1 : SpanFeatureComponent (atomOwner ⟨1515,by decide⟩) 122 (⟨433163413,707788800,by decide,by decide⟩ : ℚ) (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1515_0_0v (by simp) n1515_0_0t1
private theorem n1515_0_0j2 : SpanFeatureComponent (atomOwner ⟨1515,by decide⟩) 122 (⟨433163413,707788800,by decide,by decide⟩ : ℚ) (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1515_0_0v (by simp) n1515_0_0t2
private theorem n1515_0_0j3 : SpanFeatureComponent (atomOwner ⟨1515,by decide⟩) 122 (⟨433163413,707788800,by decide,by decide⟩ : ℚ) (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1515_0_0v (by simp) n1515_0_0t3
private theorem n1515_0_0j5 : SpanFeatureComponent (atomOwner ⟨1515,by decide⟩) 122 (⟨433163413,707788800,by decide,by decide⟩ : ℚ) (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1515_0_0v (by simp) n1515_0_0t5
private theorem n1515_0_0j6 : SpanFeatureComponent (atomOwner ⟨1515,by decide⟩) 122 (⟨433163413,707788800,by decide,by decide⟩ : ℚ) (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1515_0_0v (fun _ => activeSpan122) n1515_0_0t6
private theorem n1515_0_0j7 : SpanFeatureComponent (atomOwner ⟨1515,by decide⟩) 122 (⟨433163413,707788800,by decide,by decide⟩ : ℚ) (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1515_0_0v (by simp) n1515_0_0t7
private theorem n1515_0_0j8 : SpanFeatureComponent (atomOwner ⟨1515,by decide⟩) 122 (⟨433163413,707788800,by decide,by decide⟩ : ℚ) (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1515_0_0v (by simp) n1515_0_0t8
private theorem n1515_0_0j9 : SpanFeatureComponent (atomOwner ⟨1515,by decide⟩) 122 (⟨433163413,707788800,by decide,by decide⟩ : ℚ) (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1515_0_0v (by simp) n1515_0_0t9
private theorem n1515_0_0j4 : SpanFeatureComponent (atomOwner ⟨1515,by decide⟩) 122 (⟨433163413,707788800,by decide,by decide⟩ : ℚ) (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1515_valid endpointValue1516_valid endpointPass1515_4
private theorem n1515_0_0j10 : SpanFeatureComponent (atomOwner ⟨1515,by decide⟩) 122 (⟨433163413,707788800,by decide,by decide⟩ : ℚ) (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1515_valid endpointValue1516_valid endpointPass1515_10
theorem atomReplay1515 : Numerics.SpanFeatureBounds (atomOwner ⟨1515,by decide⟩) (atomSpan ⟨1515,by decide⟩) (atomLeft ⟨1515,by decide⟩) (atomRight ⟨1515,by decide⟩) := by
  have hs : atomSpan ⟨1515,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1515,by decide⟩ = (⟨433163413,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1515,by decide⟩ = (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1515_0_0j0
  · exact n1515_0_0j1
  · exact n1515_0_0j2
  · exact n1515_0_0j3
  · exact n1515_0_0j4
  · exact n1515_0_0j5
  · exact n1515_0_0j6
  · exact n1515_0_0j7
  · exact n1515_0_0j8
  · exact n1515_0_0j9
  · exact n1515_0_0j10
private theorem n1516_0_0j0 : SpanFeatureComponent (atomOwner ⟨1516,by decide⟩) 122 (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) (⟨250689,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1516_0_0v (by simp) n1516_0_0t0
private theorem n1516_0_0j1 : SpanFeatureComponent (atomOwner ⟨1516,by decide⟩) 122 (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) (⟨250689,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1516_0_0v (by simp) n1516_0_0t1
private theorem n1516_0_0j2 : SpanFeatureComponent (atomOwner ⟨1516,by decide⟩) 122 (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) (⟨250689,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1516_0_0v (by simp) n1516_0_0t2
private theorem n1516_0_0j3 : SpanFeatureComponent (atomOwner ⟨1516,by decide⟩) 122 (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) (⟨250689,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1516_0_0v (by simp) n1516_0_0t3
private theorem n1516_0_0j5 : SpanFeatureComponent (atomOwner ⟨1516,by decide⟩) 122 (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) (⟨250689,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1516_0_0v (by simp) n1516_0_0t5
private theorem n1516_0_0j6 : SpanFeatureComponent (atomOwner ⟨1516,by decide⟩) 122 (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) (⟨250689,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1516_0_0v (fun _ => activeSpan122) n1516_0_0t6
private theorem n1516_0_0j7 : SpanFeatureComponent (atomOwner ⟨1516,by decide⟩) 122 (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) (⟨250689,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1516_0_0v (by simp) n1516_0_0t7
private theorem n1516_0_0j8 : SpanFeatureComponent (atomOwner ⟨1516,by decide⟩) 122 (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) (⟨250689,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1516_0_0v (by simp) n1516_0_0t8
private theorem n1516_0_0j9 : SpanFeatureComponent (atomOwner ⟨1516,by decide⟩) 122 (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) (⟨250689,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1516_0_0v (by simp) n1516_0_0t9
private theorem n1516_0_0j4 : SpanFeatureComponent (atomOwner ⟨1516,by decide⟩) 122 (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) (⟨250689,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1516_valid endpointValue1517_valid endpointPass1516_4
private theorem n1516_0_0j10 : SpanFeatureComponent (atomOwner ⟨1516,by decide⟩) 122 (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) (⟨250689,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1516_valid endpointValue1517_valid endpointPass1516_10
theorem atomReplay1516 : Numerics.SpanFeatureBounds (atomOwner ⟨1516,by decide⟩) (atomSpan ⟨1516,by decide⟩) (atomLeft ⟨1516,by decide⟩) (atomRight ⟨1516,by decide⟩) := by
  have hs : atomSpan ⟨1516,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1516,by decide⟩ = (⟨693083189,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1516,by decide⟩ = (⟨250689,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1516_0_0j0
  · exact n1516_0_0j1
  · exact n1516_0_0j2
  · exact n1516_0_0j3
  · exact n1516_0_0j4
  · exact n1516_0_0j5
  · exact n1516_0_0j6
  · exact n1516_0_0j7
  · exact n1516_0_0j8
  · exact n1516_0_0j9
  · exact n1516_0_0j10
private theorem n1517_0_0j0 : SpanFeatureComponent (atomOwner ⟨1517,by decide⟩) 122 (⟨250689,409600,by decide,by decide⟩ : ℚ) (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1517_0_0v (by simp) n1517_0_0t0
private theorem n1517_0_0j1 : SpanFeatureComponent (atomOwner ⟨1517,by decide⟩) 122 (⟨250689,409600,by decide,by decide⟩ : ℚ) (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1517_0_0v (by simp) n1517_0_0t1
private theorem n1517_0_0j2 : SpanFeatureComponent (atomOwner ⟨1517,by decide⟩) 122 (⟨250689,409600,by decide,by decide⟩ : ℚ) (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1517_0_0v (by simp) n1517_0_0t2
private theorem n1517_0_0j3 : SpanFeatureComponent (atomOwner ⟨1517,by decide⟩) 122 (⟨250689,409600,by decide,by decide⟩ : ℚ) (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1517_0_0v (by simp) n1517_0_0t3
private theorem n1517_0_0j5 : SpanFeatureComponent (atomOwner ⟨1517,by decide⟩) 122 (⟨250689,409600,by decide,by decide⟩ : ℚ) (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1517_0_0v (by simp) n1517_0_0t5
private theorem n1517_0_0j6 : SpanFeatureComponent (atomOwner ⟨1517,by decide⟩) 122 (⟨250689,409600,by decide,by decide⟩ : ℚ) (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1517_0_0v (fun _ => activeSpan122) n1517_0_0t6
private theorem n1517_0_0j7 : SpanFeatureComponent (atomOwner ⟨1517,by decide⟩) 122 (⟨250689,409600,by decide,by decide⟩ : ℚ) (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1517_0_0v (by simp) n1517_0_0t7
private theorem n1517_0_0j8 : SpanFeatureComponent (atomOwner ⟨1517,by decide⟩) 122 (⟨250689,409600,by decide,by decide⟩ : ℚ) (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1517_0_0v (by simp) n1517_0_0t8
private theorem n1517_0_0j9 : SpanFeatureComponent (atomOwner ⟨1517,by decide⟩) 122 (⟨250689,409600,by decide,by decide⟩ : ℚ) (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1517_0_0v (by simp) n1517_0_0t9
private theorem n1517_0_0j4 : SpanFeatureComponent (atomOwner ⟨1517,by decide⟩) 122 (⟨250689,409600,by decide,by decide⟩ : ℚ) (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1517_valid endpointValue1518_valid endpointPass1517_4
private theorem n1517_0_0j10 : SpanFeatureComponent (atomOwner ⟨1517,by decide⟩) 122 (⟨250689,409600,by decide,by decide⟩ : ℚ) (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1517_valid endpointValue1518_valid endpointPass1517_10
theorem atomReplay1517 : Numerics.SpanFeatureBounds (atomOwner ⟨1517,by decide⟩) (atomSpan ⟨1517,by decide⟩) (atomLeft ⟨1517,by decide⟩) (atomRight ⟨1517,by decide⟩) := by
  have hs : atomSpan ⟨1517,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1517,by decide⟩ = (⟨250689,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1517,by decide⟩ = (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1517_0_0j0
  · exact n1517_0_0j1
  · exact n1517_0_0j2
  · exact n1517_0_0j3
  · exact n1517_0_0j4
  · exact n1517_0_0j5
  · exact n1517_0_0j6
  · exact n1517_0_0j7
  · exact n1517_0_0j8
  · exact n1517_0_0j9
  · exact n1517_0_0j10
private theorem n1518_0_0j0 : SpanFeatureComponent (atomOwner ⟨1518,by decide⟩) 122 (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) (⟨433217843,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1518_0_0v (by simp) n1518_0_0t0
private theorem n1518_0_0j1 : SpanFeatureComponent (atomOwner ⟨1518,by decide⟩) 122 (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) (⟨433217843,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1518_0_0v (by simp) n1518_0_0t1
private theorem n1518_0_0j2 : SpanFeatureComponent (atomOwner ⟨1518,by decide⟩) 122 (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) (⟨433217843,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1518_0_0v (by simp) n1518_0_0t2
private theorem n1518_0_0j3 : SpanFeatureComponent (atomOwner ⟨1518,by decide⟩) 122 (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) (⟨433217843,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1518_0_0v (by simp) n1518_0_0t3
private theorem n1518_0_0j5 : SpanFeatureComponent (atomOwner ⟨1518,by decide⟩) 122 (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) (⟨433217843,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1518_0_0v (by simp) n1518_0_0t5
private theorem n1518_0_0j6 : SpanFeatureComponent (atomOwner ⟨1518,by decide⟩) 122 (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) (⟨433217843,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1518_0_0v (fun _ => activeSpan122) n1518_0_0t6
private theorem n1518_0_0j7 : SpanFeatureComponent (atomOwner ⟨1518,by decide⟩) 122 (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) (⟨433217843,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1518_0_0v (by simp) n1518_0_0t7
private theorem n1518_0_0j8 : SpanFeatureComponent (atomOwner ⟨1518,by decide⟩) 122 (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) (⟨433217843,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1518_0_0v (by simp) n1518_0_0t8
private theorem n1518_0_0j9 : SpanFeatureComponent (atomOwner ⟨1518,by decide⟩) 122 (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) (⟨433217843,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1518_0_0v (by simp) n1518_0_0t9
private theorem n1518_0_0j4 : SpanFeatureComponent (atomOwner ⟨1518,by decide⟩) 122 (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) (⟨433217843,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1518_valid endpointValue1519_valid endpointPass1518_4
private theorem n1518_0_0j10 : SpanFeatureComponent (atomOwner ⟨1518,by decide⟩) 122 (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) (⟨433217843,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1518_valid endpointValue1519_valid endpointPass1518_10
theorem atomReplay1518 : Numerics.SpanFeatureBounds (atomOwner ⟨1518,by decide⟩) (atomSpan ⟨1518,by decide⟩) (atomLeft ⟨1518,by decide⟩) (atomRight ⟨1518,by decide⟩) := by
  have hs : atomSpan ⟨1518,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1518,by decide⟩ = (⟨3465633671,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1518,by decide⟩ = (⟨433217843,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1518_0_0j0
  · exact n1518_0_0j1
  · exact n1518_0_0j2
  · exact n1518_0_0j3
  · exact n1518_0_0j4
  · exact n1518_0_0j5
  · exact n1518_0_0j6
  · exact n1518_0_0j7
  · exact n1518_0_0j8
  · exact n1518_0_0j9
  · exact n1518_0_0j10
private theorem n1519_0_0j0 : SpanFeatureComponent (atomOwner ⟨1519,by decide⟩) 122 (⟨433217843,707788800,by decide,by decide⟩ : ℚ) (⟨128364887,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1519_0_0v (by simp) n1519_0_0t0
private theorem n1519_0_0j1 : SpanFeatureComponent (atomOwner ⟨1519,by decide⟩) 122 (⟨433217843,707788800,by decide,by decide⟩ : ℚ) (⟨128364887,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1519_0_0v (by simp) n1519_0_0t1
private theorem n1519_0_0j2 : SpanFeatureComponent (atomOwner ⟨1519,by decide⟩) 122 (⟨433217843,707788800,by decide,by decide⟩ : ℚ) (⟨128364887,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1519_0_0v (by simp) n1519_0_0t2
private theorem n1519_0_0j3 : SpanFeatureComponent (atomOwner ⟨1519,by decide⟩) 122 (⟨433217843,707788800,by decide,by decide⟩ : ℚ) (⟨128364887,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1519_0_0v (by simp) n1519_0_0t3
private theorem n1519_0_0j5 : SpanFeatureComponent (atomOwner ⟨1519,by decide⟩) 122 (⟨433217843,707788800,by decide,by decide⟩ : ℚ) (⟨128364887,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1519_0_0v (by simp) n1519_0_0t5
private theorem n1519_0_0j6 : SpanFeatureComponent (atomOwner ⟨1519,by decide⟩) 122 (⟨433217843,707788800,by decide,by decide⟩ : ℚ) (⟨128364887,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1519_0_0v (fun _ => activeSpan122) n1519_0_0t6
private theorem n1519_0_0j7 : SpanFeatureComponent (atomOwner ⟨1519,by decide⟩) 122 (⟨433217843,707788800,by decide,by decide⟩ : ℚ) (⟨128364887,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1519_0_0v (by simp) n1519_0_0t7
private theorem n1519_0_0j8 : SpanFeatureComponent (atomOwner ⟨1519,by decide⟩) 122 (⟨433217843,707788800,by decide,by decide⟩ : ℚ) (⟨128364887,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1519_0_0v (by simp) n1519_0_0t8
private theorem n1519_0_0j9 : SpanFeatureComponent (atomOwner ⟨1519,by decide⟩) 122 (⟨433217843,707788800,by decide,by decide⟩ : ℚ) (⟨128364887,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1519_0_0v (by simp) n1519_0_0t9
private theorem n1519_0_0j4 : SpanFeatureComponent (atomOwner ⟨1519,by decide⟩) 122 (⟨433217843,707788800,by decide,by decide⟩ : ℚ) (⟨128364887,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1519_valid endpointValue1520_valid endpointPass1519_4
private theorem n1519_0_0j10 : SpanFeatureComponent (atomOwner ⟨1519,by decide⟩) 122 (⟨433217843,707788800,by decide,by decide⟩ : ℚ) (⟨128364887,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1519_valid endpointValue1520_valid endpointPass1519_10
theorem atomReplay1519 : Numerics.SpanFeatureBounds (atomOwner ⟨1519,by decide⟩) (atomSpan ⟨1519,by decide⟩) (atomLeft ⟨1519,by decide⟩) (atomRight ⟨1519,by decide⟩) := by
  have hs : atomSpan ⟨1519,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1519,by decide⟩ = (⟨433217843,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1519,by decide⟩ = (⟨128364887,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1519_0_0j0
  · exact n1519_0_0j1
  · exact n1519_0_0j2
  · exact n1519_0_0j3
  · exact n1519_0_0j4
  · exact n1519_0_0j5
  · exact n1519_0_0j6
  · exact n1519_0_0j7
  · exact n1519_0_0j8
  · exact n1519_0_0j9
  · exact n1519_0_0j10
private theorem n1520_0_0j0 : SpanFeatureComponent (atomOwner ⟨1520,by decide⟩) 122 (⟨128364887,209715200,by decide,by decide⟩ : ℚ) (⟨10831129,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1520_0_0v (by simp) n1520_0_0t0
private theorem n1520_0_0j1 : SpanFeatureComponent (atomOwner ⟨1520,by decide⟩) 122 (⟨128364887,209715200,by decide,by decide⟩ : ℚ) (⟨10831129,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1520_0_0v (by simp) n1520_0_0t1
private theorem n1520_0_0j2 : SpanFeatureComponent (atomOwner ⟨1520,by decide⟩) 122 (⟨128364887,209715200,by decide,by decide⟩ : ℚ) (⟨10831129,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1520_0_0v (by simp) n1520_0_0t2
private theorem n1520_0_0j3 : SpanFeatureComponent (atomOwner ⟨1520,by decide⟩) 122 (⟨128364887,209715200,by decide,by decide⟩ : ℚ) (⟨10831129,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1520_0_0v (by simp) n1520_0_0t3
private theorem n1520_0_0j5 : SpanFeatureComponent (atomOwner ⟨1520,by decide⟩) 122 (⟨128364887,209715200,by decide,by decide⟩ : ℚ) (⟨10831129,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1520_0_0v (by simp) n1520_0_0t5
private theorem n1520_0_0j6 : SpanFeatureComponent (atomOwner ⟨1520,by decide⟩) 122 (⟨128364887,209715200,by decide,by decide⟩ : ℚ) (⟨10831129,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1520_0_0v (fun _ => activeSpan122) n1520_0_0t6
private theorem n1520_0_0j7 : SpanFeatureComponent (atomOwner ⟨1520,by decide⟩) 122 (⟨128364887,209715200,by decide,by decide⟩ : ℚ) (⟨10831129,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1520_0_0v (by simp) n1520_0_0t7
private theorem n1520_0_0j8 : SpanFeatureComponent (atomOwner ⟨1520,by decide⟩) 122 (⟨128364887,209715200,by decide,by decide⟩ : ℚ) (⟨10831129,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1520_0_0v (by simp) n1520_0_0t8
private theorem n1520_0_0j9 : SpanFeatureComponent (atomOwner ⟨1520,by decide⟩) 122 (⟨128364887,209715200,by decide,by decide⟩ : ℚ) (⟨10831129,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1520_0_0v (by simp) n1520_0_0t9
private theorem n1520_0_0j4 : SpanFeatureComponent (atomOwner ⟨1520,by decide⟩) 122 (⟨128364887,209715200,by decide,by decide⟩ : ℚ) (⟨10831129,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1520_valid endpointValue1521_valid endpointPass1520_4
private theorem n1520_0_0j10 : SpanFeatureComponent (atomOwner ⟨1520,by decide⟩) 122 (⟨128364887,209715200,by decide,by decide⟩ : ℚ) (⟨10831129,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1520_valid endpointValue1521_valid endpointPass1520_10
theorem atomReplay1520 : Numerics.SpanFeatureBounds (atomOwner ⟨1520,by decide⟩) (atomSpan ⟨1520,by decide⟩) (atomLeft ⟨1520,by decide⟩) (atomRight ⟨1520,by decide⟩) := by
  have hs : atomSpan ⟨1520,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1520,by decide⟩ = (⟨128364887,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1520,by decide⟩ = (⟨10831129,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1520_0_0j0
  · exact n1520_0_0j1
  · exact n1520_0_0j2
  · exact n1520_0_0j3
  · exact n1520_0_0j4
  · exact n1520_0_0j5
  · exact n1520_0_0j6
  · exact n1520_0_0j7
  · exact n1520_0_0j8
  · exact n1520_0_0j9
  · exact n1520_0_0j10
private theorem n1521_0_0j0 : SpanFeatureComponent (atomOwner ⟨1521,by decide⟩) 122 (⟨10831129,17694720,by decide,by decide⟩ : ℚ) (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1521_0_0v (by simp) n1521_0_0t0
private theorem n1521_0_0j1 : SpanFeatureComponent (atomOwner ⟨1521,by decide⟩) 122 (⟨10831129,17694720,by decide,by decide⟩ : ℚ) (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1521_0_0v (by simp) n1521_0_0t1
private theorem n1521_0_0j2 : SpanFeatureComponent (atomOwner ⟨1521,by decide⟩) 122 (⟨10831129,17694720,by decide,by decide⟩ : ℚ) (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1521_0_0v (by simp) n1521_0_0t2
private theorem n1521_0_0j3 : SpanFeatureComponent (atomOwner ⟨1521,by decide⟩) 122 (⟨10831129,17694720,by decide,by decide⟩ : ℚ) (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1521_0_0v (by simp) n1521_0_0t3
private theorem n1521_0_0j5 : SpanFeatureComponent (atomOwner ⟨1521,by decide⟩) 122 (⟨10831129,17694720,by decide,by decide⟩ : ℚ) (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1521_0_0v (by simp) n1521_0_0t5
private theorem n1521_0_0j6 : SpanFeatureComponent (atomOwner ⟨1521,by decide⟩) 122 (⟨10831129,17694720,by decide,by decide⟩ : ℚ) (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1521_0_0v (fun _ => activeSpan122) n1521_0_0t6
private theorem n1521_0_0j7 : SpanFeatureComponent (atomOwner ⟨1521,by decide⟩) 122 (⟨10831129,17694720,by decide,by decide⟩ : ℚ) (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1521_0_0v (by simp) n1521_0_0t7
private theorem n1521_0_0j8 : SpanFeatureComponent (atomOwner ⟨1521,by decide⟩) 122 (⟨10831129,17694720,by decide,by decide⟩ : ℚ) (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1521_0_0v (by simp) n1521_0_0t8
private theorem n1521_0_0j9 : SpanFeatureComponent (atomOwner ⟨1521,by decide⟩) 122 (⟨10831129,17694720,by decide,by decide⟩ : ℚ) (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1521_0_0v (by simp) n1521_0_0t9
private theorem n1521_0_0j4 : SpanFeatureComponent (atomOwner ⟨1521,by decide⟩) 122 (⟨10831129,17694720,by decide,by decide⟩ : ℚ) (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1521_valid endpointValue1522_valid endpointPass1521_4
private theorem n1521_0_0j10 : SpanFeatureComponent (atomOwner ⟨1521,by decide⟩) 122 (⟨10831129,17694720,by decide,by decide⟩ : ℚ) (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1521_valid endpointValue1522_valid endpointPass1521_10
theorem atomReplay1521 : Numerics.SpanFeatureBounds (atomOwner ⟨1521,by decide⟩) (atomSpan ⟨1521,by decide⟩) (atomLeft ⟨1521,by decide⟩) (atomRight ⟨1521,by decide⟩) := by
  have hs : atomSpan ⟨1521,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1521,by decide⟩ = (⟨10831129,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1521,by decide⟩ = (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1521_0_0j0
  · exact n1521_0_0j1
  · exact n1521_0_0j2
  · exact n1521_0_0j3
  · exact n1521_0_0j4
  · exact n1521_0_0j5
  · exact n1521_0_0j6
  · exact n1521_0_0j7
  · exact n1521_0_0j8
  · exact n1521_0_0j9
  · exact n1521_0_0j10
private theorem n1522_0_0j0 : SpanFeatureComponent (atomOwner ⟨1522,by decide⟩) 122 (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) (⟨16047131,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1522_0_0v (by simp) n1522_0_0t0
private theorem n1522_0_0j1 : SpanFeatureComponent (atomOwner ⟨1522,by decide⟩) 122 (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) (⟨16047131,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1522_0_0v (by simp) n1522_0_0t1
private theorem n1522_0_0j2 : SpanFeatureComponent (atomOwner ⟨1522,by decide⟩) 122 (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) (⟨16047131,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1522_0_0v (by simp) n1522_0_0t2
private theorem n1522_0_0j3 : SpanFeatureComponent (atomOwner ⟨1522,by decide⟩) 122 (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) (⟨16047131,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1522_0_0v (by simp) n1522_0_0t3
private theorem n1522_0_0j5 : SpanFeatureComponent (atomOwner ⟨1522,by decide⟩) 122 (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) (⟨16047131,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1522_0_0v (by simp) n1522_0_0t5
private theorem n1522_0_0j6 : SpanFeatureComponent (atomOwner ⟨1522,by decide⟩) 122 (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) (⟨16047131,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1522_0_0v (fun _ => activeSpan122) n1522_0_0t6
private theorem n1522_0_0j7 : SpanFeatureComponent (atomOwner ⟨1522,by decide⟩) 122 (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) (⟨16047131,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1522_0_0v (by simp) n1522_0_0t7
private theorem n1522_0_0j8 : SpanFeatureComponent (atomOwner ⟨1522,by decide⟩) 122 (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) (⟨16047131,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1522_0_0v (by simp) n1522_0_0t8
private theorem n1522_0_0j9 : SpanFeatureComponent (atomOwner ⟨1522,by decide⟩) 122 (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) (⟨16047131,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1522_0_0v (by simp) n1522_0_0t9
private theorem n1522_0_0j4 : SpanFeatureComponent (atomOwner ⟨1522,by decide⟩) 122 (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) (⟨16047131,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1522_valid endpointValue1523_valid endpointPass1522_4
private theorem n1522_0_0j10 : SpanFeatureComponent (atomOwner ⟨1522,by decide⟩) 122 (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) (⟨16047131,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1522_valid endpointValue1523_valid endpointPass1522_10
theorem atomReplay1522 : Numerics.SpanFeatureBounds (atomOwner ⟨1522,by decide⟩) (atomSpan ⟨1522,by decide⟩) (atomLeft ⟨1522,by decide⟩) (atomRight ⟨1522,by decide⟩) := by
  have hs : atomSpan ⟨1522,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1522,by decide⟩ = (⟨3466070731,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1522,by decide⟩ = (⟨16047131,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1522_0_0j0
  · exact n1522_0_0j1
  · exact n1522_0_0j2
  · exact n1522_0_0j3
  · exact n1522_0_0j4
  · exact n1522_0_0j5
  · exact n1522_0_0j6
  · exact n1522_0_0j7
  · exact n1522_0_0j8
  · exact n1522_0_0j9
  · exact n1522_0_0j10
private theorem n1523_0_0j0 : SpanFeatureComponent (atomOwner ⟨1523,by decide⟩) 122 (⟨16047131,26214400,by decide,by decide⟩ : ℚ) (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1523_0_0v (by simp) n1523_0_0t0
private theorem n1523_0_0j1 : SpanFeatureComponent (atomOwner ⟨1523,by decide⟩) 122 (⟨16047131,26214400,by decide,by decide⟩ : ℚ) (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1523_0_0v (by simp) n1523_0_0t1
private theorem n1523_0_0j2 : SpanFeatureComponent (atomOwner ⟨1523,by decide⟩) 122 (⟨16047131,26214400,by decide,by decide⟩ : ℚ) (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1523_0_0v (by simp) n1523_0_0t2
private theorem n1523_0_0j3 : SpanFeatureComponent (atomOwner ⟨1523,by decide⟩) 122 (⟨16047131,26214400,by decide,by decide⟩ : ℚ) (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1523_0_0v (by simp) n1523_0_0t3
private theorem n1523_0_0j5 : SpanFeatureComponent (atomOwner ⟨1523,by decide⟩) 122 (⟨16047131,26214400,by decide,by decide⟩ : ℚ) (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1523_0_0v (by simp) n1523_0_0t5
private theorem n1523_0_0j6 : SpanFeatureComponent (atomOwner ⟨1523,by decide⟩) 122 (⟨16047131,26214400,by decide,by decide⟩ : ℚ) (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1523_0_0v (fun _ => activeSpan122) n1523_0_0t6
private theorem n1523_0_0j7 : SpanFeatureComponent (atomOwner ⟨1523,by decide⟩) 122 (⟨16047131,26214400,by decide,by decide⟩ : ℚ) (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1523_0_0v (by simp) n1523_0_0t7
private theorem n1523_0_0j8 : SpanFeatureComponent (atomOwner ⟨1523,by decide⟩) 122 (⟨16047131,26214400,by decide,by decide⟩ : ℚ) (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1523_0_0v (by simp) n1523_0_0t8
private theorem n1523_0_0j9 : SpanFeatureComponent (atomOwner ⟨1523,by decide⟩) 122 (⟨16047131,26214400,by decide,by decide⟩ : ℚ) (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1523_0_0v (by simp) n1523_0_0t9
private theorem n1523_0_0j4 : SpanFeatureComponent (atomOwner ⟨1523,by decide⟩) 122 (⟨16047131,26214400,by decide,by decide⟩ : ℚ) (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1523_valid endpointValue1524_valid endpointPass1523_4
private theorem n1523_0_0j10 : SpanFeatureComponent (atomOwner ⟨1523,by decide⟩) 122 (⟨16047131,26214400,by decide,by decide⟩ : ℚ) (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1523_valid endpointValue1524_valid endpointPass1523_10
theorem atomReplay1523 : Numerics.SpanFeatureBounds (atomOwner ⟨1523,by decide⟩) (atomSpan ⟨1523,by decide⟩) (atomLeft ⟨1523,by decide⟩) (atomRight ⟨1523,by decide⟩) := by
  have hs : atomSpan ⟨1523,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1523,by decide⟩ = (⟨16047131,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1523,by decide⟩ = (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1523_0_0j0
  · exact n1523_0_0j1
  · exact n1523_0_0j2
  · exact n1523_0_0j3
  · exact n1523_0_0j4
  · exact n1523_0_0j5
  · exact n1523_0_0j6
  · exact n1523_0_0j7
  · exact n1523_0_0j8
  · exact n1523_0_0j9
  · exact n1523_0_0j10
private theorem n1524_0_0j0 : SpanFeatureComponent (atomOwner ⟨1524,by decide⟩) 122 (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) (⟨846289,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1524_0_0v (by simp) n1524_0_0t0
private theorem n1524_0_0j1 : SpanFeatureComponent (atomOwner ⟨1524,by decide⟩) 122 (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) (⟨846289,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1524_0_0v (by simp) n1524_0_0t1
private theorem n1524_0_0j2 : SpanFeatureComponent (atomOwner ⟨1524,by decide⟩) 122 (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) (⟨846289,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1524_0_0v (by simp) n1524_0_0t2
private theorem n1524_0_0j3 : SpanFeatureComponent (atomOwner ⟨1524,by decide⟩) 122 (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) (⟨846289,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1524_0_0v (by simp) n1524_0_0t3
private theorem n1524_0_0j5 : SpanFeatureComponent (atomOwner ⟨1524,by decide⟩) 122 (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) (⟨846289,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1524_0_0v (by simp) n1524_0_0t5
private theorem n1524_0_0j6 : SpanFeatureComponent (atomOwner ⟨1524,by decide⟩) 122 (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) (⟨846289,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1524_0_0v (fun _ => activeSpan122) n1524_0_0t6
private theorem n1524_0_0j7 : SpanFeatureComponent (atomOwner ⟨1524,by decide⟩) 122 (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) (⟨846289,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1524_0_0v (by simp) n1524_0_0t7
private theorem n1524_0_0j8 : SpanFeatureComponent (atomOwner ⟨1524,by decide⟩) 122 (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) (⟨846289,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1524_0_0v (by simp) n1524_0_0t8
private theorem n1524_0_0j9 : SpanFeatureComponent (atomOwner ⟨1524,by decide⟩) 122 (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) (⟨846289,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1524_0_0v (by simp) n1524_0_0t9
private theorem n1524_0_0j4 : SpanFeatureComponent (atomOwner ⟨1524,by decide⟩) 122 (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) (⟨846289,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1524_valid endpointValue1525_valid endpointPass1524_4
private theorem n1524_0_0j10 : SpanFeatureComponent (atomOwner ⟨1524,by decide⟩) 122 (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) (⟨846289,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1524_valid endpointValue1525_valid endpointPass1524_10
theorem atomReplay1524 : Numerics.SpanFeatureBounds (atomOwner ⟨1524,by decide⟩) (atomSpan ⟨1524,by decide⟩) (atomLeft ⟨1524,by decide⟩) (atomRight ⟨1524,by decide⟩) := by
  have hs : atomSpan ⟨1524,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1524,by decide⟩ = (⟨3466289969,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1524,by decide⟩ = (⟨846289,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1524_0_0j0
  · exact n1524_0_0j1
  · exact n1524_0_0j2
  · exact n1524_0_0j3
  · exact n1524_0_0j4
  · exact n1524_0_0j5
  · exact n1524_0_0j6
  · exact n1524_0_0j7
  · exact n1524_0_0j8
  · exact n1524_0_0j9
  · exact n1524_0_0j10
private theorem n1525_0_0j0 : SpanFeatureComponent (atomOwner ⟨1525,by decide⟩) 122 (⟨846289,1382400,by decide,by decide⟩ : ℚ) (⟨25677849,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1525_0_0v (by simp) n1525_0_0t0
private theorem n1525_0_0j1 : SpanFeatureComponent (atomOwner ⟨1525,by decide⟩) 122 (⟨846289,1382400,by decide,by decide⟩ : ℚ) (⟨25677849,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1525_0_0v (by simp) n1525_0_0t1
private theorem n1525_0_0j2 : SpanFeatureComponent (atomOwner ⟨1525,by decide⟩) 122 (⟨846289,1382400,by decide,by decide⟩ : ℚ) (⟨25677849,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1525_0_0v (by simp) n1525_0_0t2
private theorem n1525_0_0j3 : SpanFeatureComponent (atomOwner ⟨1525,by decide⟩) 122 (⟨846289,1382400,by decide,by decide⟩ : ℚ) (⟨25677849,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1525_0_0v (by simp) n1525_0_0t3
private theorem n1525_0_0j5 : SpanFeatureComponent (atomOwner ⟨1525,by decide⟩) 122 (⟨846289,1382400,by decide,by decide⟩ : ℚ) (⟨25677849,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1525_0_0v (by simp) n1525_0_0t5
private theorem n1525_0_0j6 : SpanFeatureComponent (atomOwner ⟨1525,by decide⟩) 122 (⟨846289,1382400,by decide,by decide⟩ : ℚ) (⟨25677849,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1525_0_0v (fun _ => activeSpan122) n1525_0_0t6
private theorem n1525_0_0j7 : SpanFeatureComponent (atomOwner ⟨1525,by decide⟩) 122 (⟨846289,1382400,by decide,by decide⟩ : ℚ) (⟨25677849,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1525_0_0v (by simp) n1525_0_0t7
private theorem n1525_0_0j8 : SpanFeatureComponent (atomOwner ⟨1525,by decide⟩) 122 (⟨846289,1382400,by decide,by decide⟩ : ℚ) (⟨25677849,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1525_0_0v (by simp) n1525_0_0t8
private theorem n1525_0_0j9 : SpanFeatureComponent (atomOwner ⟨1525,by decide⟩) 122 (⟨846289,1382400,by decide,by decide⟩ : ℚ) (⟨25677849,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1525_0_0v (by simp) n1525_0_0t9
private theorem n1525_0_0j4 : SpanFeatureComponent (atomOwner ⟨1525,by decide⟩) 122 (⟨846289,1382400,by decide,by decide⟩ : ℚ) (⟨25677849,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1525_valid endpointValue1526_valid endpointPass1525_4
private theorem n1525_0_0j10 : SpanFeatureComponent (atomOwner ⟨1525,by decide⟩) 122 (⟨846289,1382400,by decide,by decide⟩ : ℚ) (⟨25677849,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1525_valid endpointValue1526_valid endpointPass1525_10
theorem atomReplay1525 : Numerics.SpanFeatureBounds (atomOwner ⟨1525,by decide⟩) (atomSpan ⟨1525,by decide⟩) (atomLeft ⟨1525,by decide⟩) (atomRight ⟨1525,by decide⟩) := by
  have hs : atomSpan ⟨1525,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1525,by decide⟩ = (⟨846289,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1525,by decide⟩ = (⟨25677849,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1525_0_0j0
  · exact n1525_0_0j1
  · exact n1525_0_0j2
  · exact n1525_0_0j3
  · exact n1525_0_0j4
  · exact n1525_0_0j5
  · exact n1525_0_0j6
  · exact n1525_0_0j7
  · exact n1525_0_0j8
  · exact n1525_0_0j9
  · exact n1525_0_0j10
private theorem n1526_0_0j0 : SpanFeatureComponent (atomOwner ⟨1526,by decide⟩) 122 (⟨25677849,41943040,by decide,by decide⟩ : ℚ) (⟨433327447,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1526_0_0v (by simp) n1526_0_0t0
private theorem n1526_0_0j1 : SpanFeatureComponent (atomOwner ⟨1526,by decide⟩) 122 (⟨25677849,41943040,by decide,by decide⟩ : ℚ) (⟨433327447,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1526_0_0v (by simp) n1526_0_0t1
private theorem n1526_0_0j2 : SpanFeatureComponent (atomOwner ⟨1526,by decide⟩) 122 (⟨25677849,41943040,by decide,by decide⟩ : ℚ) (⟨433327447,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1526_0_0v (by simp) n1526_0_0t2
private theorem n1526_0_0j3 : SpanFeatureComponent (atomOwner ⟨1526,by decide⟩) 122 (⟨25677849,41943040,by decide,by decide⟩ : ℚ) (⟨433327447,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1526_0_0v (by simp) n1526_0_0t3
private theorem n1526_0_0j5 : SpanFeatureComponent (atomOwner ⟨1526,by decide⟩) 122 (⟨25677849,41943040,by decide,by decide⟩ : ℚ) (⟨433327447,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1526_0_0v (by simp) n1526_0_0t5
private theorem n1526_0_0j6 : SpanFeatureComponent (atomOwner ⟨1526,by decide⟩) 122 (⟨25677849,41943040,by decide,by decide⟩ : ℚ) (⟨433327447,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1526_0_0v (fun _ => activeSpan122) n1526_0_0t6
private theorem n1526_0_0j7 : SpanFeatureComponent (atomOwner ⟨1526,by decide⟩) 122 (⟨25677849,41943040,by decide,by decide⟩ : ℚ) (⟨433327447,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1526_0_0v (by simp) n1526_0_0t7
private theorem n1526_0_0j8 : SpanFeatureComponent (atomOwner ⟨1526,by decide⟩) 122 (⟨25677849,41943040,by decide,by decide⟩ : ℚ) (⟨433327447,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1526_0_0v (by simp) n1526_0_0t8
private theorem n1526_0_0j9 : SpanFeatureComponent (atomOwner ⟨1526,by decide⟩) 122 (⟨25677849,41943040,by decide,by decide⟩ : ℚ) (⟨433327447,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1526_0_0v (by simp) n1526_0_0t9
private theorem n1526_0_0j4 : SpanFeatureComponent (atomOwner ⟨1526,by decide⟩) 122 (⟨25677849,41943040,by decide,by decide⟩ : ℚ) (⟨433327447,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1526_valid endpointValue1527_valid endpointPass1526_4
private theorem n1526_0_0j10 : SpanFeatureComponent (atomOwner ⟨1526,by decide⟩) 122 (⟨25677849,41943040,by decide,by decide⟩ : ℚ) (⟨433327447,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1526_valid endpointValue1527_valid endpointPass1526_10
theorem atomReplay1526 : Numerics.SpanFeatureBounds (atomOwner ⟨1526,by decide⟩) (atomSpan ⟨1526,by decide⟩) (atomLeft ⟨1526,by decide⟩) (atomRight ⟨1526,by decide⟩) := by
  have hs : atomSpan ⟨1526,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1526,by decide⟩ = (⟨25677849,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1526,by decide⟩ = (⟨433327447,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1526_0_0j0
  · exact n1526_0_0j1
  · exact n1526_0_0j2
  · exact n1526_0_0j3
  · exact n1526_0_0j4
  · exact n1526_0_0j5
  · exact n1526_0_0j6
  · exact n1526_0_0j7
  · exact n1526_0_0j8
  · exact n1526_0_0j9
  · exact n1526_0_0j10
private theorem n1527_0_0j0 : SpanFeatureComponent (atomOwner ⟨1527,by decide⟩) 122 (⟨433327447,707788800,by decide,by decide⟩ : ℚ) (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1527_0_0v (by simp) n1527_0_0t0
private theorem n1527_0_0j1 : SpanFeatureComponent (atomOwner ⟨1527,by decide⟩) 122 (⟨433327447,707788800,by decide,by decide⟩ : ℚ) (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1527_0_0v (by simp) n1527_0_0t1
private theorem n1527_0_0j2 : SpanFeatureComponent (atomOwner ⟨1527,by decide⟩) 122 (⟨433327447,707788800,by decide,by decide⟩ : ℚ) (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1527_0_0v (by simp) n1527_0_0t2
private theorem n1527_0_0j3 : SpanFeatureComponent (atomOwner ⟨1527,by decide⟩) 122 (⟨433327447,707788800,by decide,by decide⟩ : ℚ) (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1527_0_0v (by simp) n1527_0_0t3
private theorem n1527_0_0j5 : SpanFeatureComponent (atomOwner ⟨1527,by decide⟩) 122 (⟨433327447,707788800,by decide,by decide⟩ : ℚ) (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1527_0_0v (by simp) n1527_0_0t5
private theorem n1527_0_0j6 : SpanFeatureComponent (atomOwner ⟨1527,by decide⟩) 122 (⟨433327447,707788800,by decide,by decide⟩ : ℚ) (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1527_0_0v (fun _ => activeSpan122) n1527_0_0t6
private theorem n1527_0_0j7 : SpanFeatureComponent (atomOwner ⟨1527,by decide⟩) 122 (⟨433327447,707788800,by decide,by decide⟩ : ℚ) (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1527_0_0v (by simp) n1527_0_0t7
private theorem n1527_0_0j8 : SpanFeatureComponent (atomOwner ⟨1527,by decide⟩) 122 (⟨433327447,707788800,by decide,by decide⟩ : ℚ) (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1527_0_0v (by simp) n1527_0_0t8
private theorem n1527_0_0j9 : SpanFeatureComponent (atomOwner ⟨1527,by decide⟩) 122 (⟨433327447,707788800,by decide,by decide⟩ : ℚ) (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1527_0_0v (by simp) n1527_0_0t9
private theorem n1527_0_0j4 : SpanFeatureComponent (atomOwner ⟨1527,by decide⟩) 122 (⟨433327447,707788800,by decide,by decide⟩ : ℚ) (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1527_valid endpointValue1528_valid endpointPass1527_4
private theorem n1527_0_0j10 : SpanFeatureComponent (atomOwner ⟨1527,by decide⟩) 122 (⟨433327447,707788800,by decide,by decide⟩ : ℚ) (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1527_valid endpointValue1528_valid endpointPass1527_10
theorem atomReplay1527 : Numerics.SpanFeatureBounds (atomOwner ⟨1527,by decide⟩) (atomSpan ⟨1527,by decide⟩) (atomLeft ⟨1527,by decide⟩) (atomRight ⟨1527,by decide⟩) := by
  have hs : atomSpan ⟨1527,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1527,by decide⟩ = (⟨433327447,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1527,by decide⟩ = (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1527_0_0j0
  · exact n1527_0_0j1
  · exact n1527_0_0j2
  · exact n1527_0_0j3
  · exact n1527_0_0j4
  · exact n1527_0_0j5
  · exact n1527_0_0j6
  · exact n1527_0_0j7
  · exact n1527_0_0j8
  · exact n1527_0_0j9
  · exact n1527_0_0j10
private theorem n1528_0_0j0 : SpanFeatureComponent (atomOwner ⟨1528,by decide⟩) 122 (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) (⟨2006273,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1528_0_0v (by simp) n1528_0_0t0
private theorem n1528_0_0j1 : SpanFeatureComponent (atomOwner ⟨1528,by decide⟩) 122 (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) (⟨2006273,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1528_0_0v (by simp) n1528_0_0t1
private theorem n1528_0_0j2 : SpanFeatureComponent (atomOwner ⟨1528,by decide⟩) 122 (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) (⟨2006273,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1528_0_0v (by simp) n1528_0_0t2
private theorem n1528_0_0j3 : SpanFeatureComponent (atomOwner ⟨1528,by decide⟩) 122 (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) (⟨2006273,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1528_0_0v (by simp) n1528_0_0t3
private theorem n1528_0_0j5 : SpanFeatureComponent (atomOwner ⟨1528,by decide⟩) 122 (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) (⟨2006273,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1528_0_0v (by simp) n1528_0_0t5
private theorem n1528_0_0j6 : SpanFeatureComponent (atomOwner ⟨1528,by decide⟩) 122 (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) (⟨2006273,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1528_0_0v (fun _ => activeSpan122) n1528_0_0t6
private theorem n1528_0_0j7 : SpanFeatureComponent (atomOwner ⟨1528,by decide⟩) 122 (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) (⟨2006273,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1528_0_0v (by simp) n1528_0_0t7
private theorem n1528_0_0j8 : SpanFeatureComponent (atomOwner ⟨1528,by decide⟩) 122 (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) (⟨2006273,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1528_0_0v (by simp) n1528_0_0t8
private theorem n1528_0_0j9 : SpanFeatureComponent (atomOwner ⟨1528,by decide⟩) 122 (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) (⟨2006273,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1528_0_0v (by simp) n1528_0_0t9
private theorem n1528_0_0j4 : SpanFeatureComponent (atomOwner ⟨1528,by decide⟩) 122 (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) (⟨2006273,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1528_valid endpointValue1529_valid endpointPass1528_4
private theorem n1528_0_0j10 : SpanFeatureComponent (atomOwner ⟨1528,by decide⟩) 122 (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) (⟨2006273,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1528_valid endpointValue1529_valid endpointPass1528_10
theorem atomReplay1528 : Numerics.SpanFeatureBounds (atomOwner ⟨1528,by decide⟩) (atomSpan ⟨1528,by decide⟩) (atomLeft ⟨1528,by decide⟩) (atomRight ⟨1528,by decide⟩) := by
  have hs : atomSpan ⟨1528,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1528,by decide⟩ = (⟨3466729621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1528,by decide⟩ = (⟨2006273,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1528_0_0j0
  · exact n1528_0_0j1
  · exact n1528_0_0j2
  · exact n1528_0_0j3
  · exact n1528_0_0j4
  · exact n1528_0_0j5
  · exact n1528_0_0j6
  · exact n1528_0_0j7
  · exact n1528_0_0j8
  · exact n1528_0_0j9
  · exact n1528_0_0j10
private theorem n1529_0_0j0 : SpanFeatureComponent (atomOwner ⟨1529,by decide⟩) 122 (⟨2006273,3276800,by decide,by decide⟩ : ℚ) (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1529_0_0v (by simp) n1529_0_0t0
private theorem n1529_0_0j1 : SpanFeatureComponent (atomOwner ⟨1529,by decide⟩) 122 (⟨2006273,3276800,by decide,by decide⟩ : ℚ) (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1529_0_0v (by simp) n1529_0_0t1
private theorem n1529_0_0j2 : SpanFeatureComponent (atomOwner ⟨1529,by decide⟩) 122 (⟨2006273,3276800,by decide,by decide⟩ : ℚ) (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1529_0_0v (by simp) n1529_0_0t2
private theorem n1529_0_0j3 : SpanFeatureComponent (atomOwner ⟨1529,by decide⟩) 122 (⟨2006273,3276800,by decide,by decide⟩ : ℚ) (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1529_0_0v (by simp) n1529_0_0t3
private theorem n1529_0_0j5 : SpanFeatureComponent (atomOwner ⟨1529,by decide⟩) 122 (⟨2006273,3276800,by decide,by decide⟩ : ℚ) (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1529_0_0v (by simp) n1529_0_0t5
private theorem n1529_0_0j6 : SpanFeatureComponent (atomOwner ⟨1529,by decide⟩) 122 (⟨2006273,3276800,by decide,by decide⟩ : ℚ) (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1529_0_0v (fun _ => activeSpan122) n1529_0_0t6
private theorem n1529_0_0j7 : SpanFeatureComponent (atomOwner ⟨1529,by decide⟩) 122 (⟨2006273,3276800,by decide,by decide⟩ : ℚ) (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1529_0_0v (by simp) n1529_0_0t7
private theorem n1529_0_0j8 : SpanFeatureComponent (atomOwner ⟨1529,by decide⟩) 122 (⟨2006273,3276800,by decide,by decide⟩ : ℚ) (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1529_0_0v (by simp) n1529_0_0t8
private theorem n1529_0_0j9 : SpanFeatureComponent (atomOwner ⟨1529,by decide⟩) 122 (⟨2006273,3276800,by decide,by decide⟩ : ℚ) (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1529_0_0v (by simp) n1529_0_0t9
private theorem n1529_0_0j4 : SpanFeatureComponent (atomOwner ⟨1529,by decide⟩) 122 (⟨2006273,3276800,by decide,by decide⟩ : ℚ) (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1529_valid endpointValue1530_valid endpointPass1529_4
private theorem n1529_0_0j10 : SpanFeatureComponent (atomOwner ⟨1529,by decide⟩) 122 (⟨2006273,3276800,by decide,by decide⟩ : ℚ) (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1529_valid endpointValue1530_valid endpointPass1529_10
theorem atomReplay1529 : Numerics.SpanFeatureBounds (atomOwner ⟨1529,by decide⟩) (atomSpan ⟨1529,by decide⟩) (atomLeft ⟨1529,by decide⟩) (atomRight ⟨1529,by decide⟩) := by
  have hs : atomSpan ⟨1529,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1529,by decide⟩ = (⟨2006273,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1529,by decide⟩ = (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1529_0_0j0
  · exact n1529_0_0j1
  · exact n1529_0_0j2
  · exact n1529_0_0j3
  · exact n1529_0_0j4
  · exact n1529_0_0j5
  · exact n1529_0_0j6
  · exact n1529_0_0j7
  · exact n1529_0_0j8
  · exact n1529_0_0j9
  · exact n1529_0_0j10
private theorem n1530_0_0j0 : SpanFeatureComponent (atomOwner ⟨1530,by decide⟩) 122 (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) (⟨17335301,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1530_0_0v (by simp) n1530_0_0t0
private theorem n1530_0_0j1 : SpanFeatureComponent (atomOwner ⟨1530,by decide⟩) 122 (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) (⟨17335301,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1530_0_0v (by simp) n1530_0_0t1
private theorem n1530_0_0j2 : SpanFeatureComponent (atomOwner ⟨1530,by decide⟩) 122 (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) (⟨17335301,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1530_0_0v (by simp) n1530_0_0t2
private theorem n1530_0_0j3 : SpanFeatureComponent (atomOwner ⟨1530,by decide⟩) 122 (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) (⟨17335301,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1530_0_0v (by simp) n1530_0_0t3
private theorem n1530_0_0j5 : SpanFeatureComponent (atomOwner ⟨1530,by decide⟩) 122 (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) (⟨17335301,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1530_0_0v (by simp) n1530_0_0t5
private theorem n1530_0_0j6 : SpanFeatureComponent (atomOwner ⟨1530,by decide⟩) 122 (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) (⟨17335301,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1530_0_0v (fun _ => activeSpan122) n1530_0_0t6
private theorem n1530_0_0j7 : SpanFeatureComponent (atomOwner ⟨1530,by decide⟩) 122 (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) (⟨17335301,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1530_0_0v (by simp) n1530_0_0t7
private theorem n1530_0_0j8 : SpanFeatureComponent (atomOwner ⟨1530,by decide⟩) 122 (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) (⟨17335301,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1530_0_0v (by simp) n1530_0_0t8
private theorem n1530_0_0j9 : SpanFeatureComponent (atomOwner ⟨1530,by decide⟩) 122 (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) (⟨17335301,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1530_0_0v (by simp) n1530_0_0t9
private theorem n1530_0_0j4 : SpanFeatureComponent (atomOwner ⟨1530,by decide⟩) 122 (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) (⟨17335301,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1530_valid endpointValue1531_valid endpointPass1530_4
private theorem n1530_0_0j10 : SpanFeatureComponent (atomOwner ⟨1530,by decide⟩) 122 (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) (⟨17335301,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1530_valid endpointValue1531_valid endpointPass1530_10
theorem atomReplay1530 : Numerics.SpanFeatureBounds (atomOwner ⟨1530,by decide⟩) (atomSpan ⟨1530,by decide⟩) (atomLeft ⟨1530,by decide⟩) (atomRight ⟨1530,by decide⟩) := by
  have hs : atomSpan ⟨1530,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1530,by decide⟩ = (⟨3466949939,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1530,by decide⟩ = (⟨17335301,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1530_0_0j0
  · exact n1530_0_0j1
  · exact n1530_0_0j2
  · exact n1530_0_0j3
  · exact n1530_0_0j4
  · exact n1530_0_0j5
  · exact n1530_0_0j6
  · exact n1530_0_0j7
  · exact n1530_0_0j8
  · exact n1530_0_0j9
  · exact n1530_0_0j10
private theorem n1531_0_0j0 : SpanFeatureComponent (atomOwner ⟨1531,by decide⟩) 122 (⟨17335301,28311552,by decide,by decide⟩ : ℚ) (⟨128413723,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1531_0_0v (by simp) n1531_0_0t0
private theorem n1531_0_0j1 : SpanFeatureComponent (atomOwner ⟨1531,by decide⟩) 122 (⟨17335301,28311552,by decide,by decide⟩ : ℚ) (⟨128413723,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1531_0_0v (by simp) n1531_0_0t1
private theorem n1531_0_0j2 : SpanFeatureComponent (atomOwner ⟨1531,by decide⟩) 122 (⟨17335301,28311552,by decide,by decide⟩ : ℚ) (⟨128413723,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1531_0_0v (by simp) n1531_0_0t2
private theorem n1531_0_0j3 : SpanFeatureComponent (atomOwner ⟨1531,by decide⟩) 122 (⟨17335301,28311552,by decide,by decide⟩ : ℚ) (⟨128413723,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1531_0_0v (by simp) n1531_0_0t3
private theorem n1531_0_0j5 : SpanFeatureComponent (atomOwner ⟨1531,by decide⟩) 122 (⟨17335301,28311552,by decide,by decide⟩ : ℚ) (⟨128413723,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1531_0_0v (by simp) n1531_0_0t5
private theorem n1531_0_0j6 : SpanFeatureComponent (atomOwner ⟨1531,by decide⟩) 122 (⟨17335301,28311552,by decide,by decide⟩ : ℚ) (⟨128413723,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1531_0_0v (fun _ => activeSpan122) n1531_0_0t6
private theorem n1531_0_0j7 : SpanFeatureComponent (atomOwner ⟨1531,by decide⟩) 122 (⟨17335301,28311552,by decide,by decide⟩ : ℚ) (⟨128413723,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1531_0_0v (by simp) n1531_0_0t7
private theorem n1531_0_0j8 : SpanFeatureComponent (atomOwner ⟨1531,by decide⟩) 122 (⟨17335301,28311552,by decide,by decide⟩ : ℚ) (⟨128413723,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1531_0_0v (by simp) n1531_0_0t8
private theorem n1531_0_0j9 : SpanFeatureComponent (atomOwner ⟨1531,by decide⟩) 122 (⟨17335301,28311552,by decide,by decide⟩ : ℚ) (⟨128413723,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1531_0_0v (by simp) n1531_0_0t9
private theorem n1531_0_0j4 : SpanFeatureComponent (atomOwner ⟨1531,by decide⟩) 122 (⟨17335301,28311552,by decide,by decide⟩ : ℚ) (⟨128413723,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1531_valid endpointValue1532_valid endpointPass1531_4
private theorem n1531_0_0j10 : SpanFeatureComponent (atomOwner ⟨1531,by decide⟩) 122 (⟨17335301,28311552,by decide,by decide⟩ : ℚ) (⟨128413723,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1531_valid endpointValue1532_valid endpointPass1531_10
theorem atomReplay1531 : Numerics.SpanFeatureBounds (atomOwner ⟨1531,by decide⟩) (atomSpan ⟨1531,by decide⟩) (atomLeft ⟨1531,by decide⟩) (atomRight ⟨1531,by decide⟩) := by
  have hs : atomSpan ⟨1531,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1531,by decide⟩ = (⟨17335301,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1531,by decide⟩ = (⟨128413723,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1531_0_0j0
  · exact n1531_0_0j1
  · exact n1531_0_0j2
  · exact n1531_0_0j3
  · exact n1531_0_0j4
  · exact n1531_0_0j5
  · exact n1531_0_0j6
  · exact n1531_0_0j7
  · exact n1531_0_0j8
  · exact n1531_0_0j9
  · exact n1531_0_0j10
private theorem n1532_0_0j0 : SpanFeatureComponent (atomOwner ⟨1532,by decide⟩) 122 (⟨128413723,209715200,by decide,by decide⟩ : ℚ) (⟨6772033,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1532_0_0v (by simp) n1532_0_0t0
private theorem n1532_0_0j1 : SpanFeatureComponent (atomOwner ⟨1532,by decide⟩) 122 (⟨128413723,209715200,by decide,by decide⟩ : ℚ) (⟨6772033,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1532_0_0v (by simp) n1532_0_0t1
private theorem n1532_0_0j2 : SpanFeatureComponent (atomOwner ⟨1532,by decide⟩) 122 (⟨128413723,209715200,by decide,by decide⟩ : ℚ) (⟨6772033,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1532_0_0v (by simp) n1532_0_0t2
private theorem n1532_0_0j3 : SpanFeatureComponent (atomOwner ⟨1532,by decide⟩) 122 (⟨128413723,209715200,by decide,by decide⟩ : ℚ) (⟨6772033,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1532_0_0v (by simp) n1532_0_0t3
private theorem n1532_0_0j5 : SpanFeatureComponent (atomOwner ⟨1532,by decide⟩) 122 (⟨128413723,209715200,by decide,by decide⟩ : ℚ) (⟨6772033,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1532_0_0v (by simp) n1532_0_0t5
private theorem n1532_0_0j6 : SpanFeatureComponent (atomOwner ⟨1532,by decide⟩) 122 (⟨128413723,209715200,by decide,by decide⟩ : ℚ) (⟨6772033,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1532_0_0v (fun _ => activeSpan122) n1532_0_0t6
private theorem n1532_0_0j7 : SpanFeatureComponent (atomOwner ⟨1532,by decide⟩) 122 (⟨128413723,209715200,by decide,by decide⟩ : ℚ) (⟨6772033,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1532_0_0v (by simp) n1532_0_0t7
private theorem n1532_0_0j8 : SpanFeatureComponent (atomOwner ⟨1532,by decide⟩) 122 (⟨128413723,209715200,by decide,by decide⟩ : ℚ) (⟨6772033,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1532_0_0v (by simp) n1532_0_0t8
private theorem n1532_0_0j9 : SpanFeatureComponent (atomOwner ⟨1532,by decide⟩) 122 (⟨128413723,209715200,by decide,by decide⟩ : ℚ) (⟨6772033,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1532_0_0v (by simp) n1532_0_0t9
private theorem n1532_0_0j4 : SpanFeatureComponent (atomOwner ⟨1532,by decide⟩) 122 (⟨128413723,209715200,by decide,by decide⟩ : ℚ) (⟨6772033,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1532_valid endpointValue1533_valid endpointPass1532_4
private theorem n1532_0_0j10 : SpanFeatureComponent (atomOwner ⟨1532,by decide⟩) 122 (⟨128413723,209715200,by decide,by decide⟩ : ℚ) (⟨6772033,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1532_valid endpointValue1533_valid endpointPass1532_10
theorem atomReplay1532 : Numerics.SpanFeatureBounds (atomOwner ⟨1532,by decide⟩) (atomSpan ⟨1532,by decide⟩) (atomLeft ⟨1532,by decide⟩) (atomRight ⟨1532,by decide⟩) := by
  have hs : atomSpan ⟨1532,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1532,by decide⟩ = (⟨128413723,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1532,by decide⟩ = (⟨6772033,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1532_0_0j0
  · exact n1532_0_0j1
  · exact n1532_0_0j2
  · exact n1532_0_0j3
  · exact n1532_0_0j4
  · exact n1532_0_0j5
  · exact n1532_0_0j6
  · exact n1532_0_0j7
  · exact n1532_0_0j8
  · exact n1532_0_0j9
  · exact n1532_0_0j10
private theorem n1533_0_0j0 : SpanFeatureComponent (atomOwner ⟨1533,by decide⟩) 122 (⟨6772033,11059200,by decide,by decide⟩ : ℚ) (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1533_0_0v (by simp) n1533_0_0t0
private theorem n1533_0_0j1 : SpanFeatureComponent (atomOwner ⟨1533,by decide⟩) 122 (⟨6772033,11059200,by decide,by decide⟩ : ℚ) (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1533_0_0v (by simp) n1533_0_0t1
private theorem n1533_0_0j2 : SpanFeatureComponent (atomOwner ⟨1533,by decide⟩) 122 (⟨6772033,11059200,by decide,by decide⟩ : ℚ) (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1533_0_0v (by simp) n1533_0_0t2
private theorem n1533_0_0j3 : SpanFeatureComponent (atomOwner ⟨1533,by decide⟩) 122 (⟨6772033,11059200,by decide,by decide⟩ : ℚ) (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1533_0_0v (by simp) n1533_0_0t3
private theorem n1533_0_0j5 : SpanFeatureComponent (atomOwner ⟨1533,by decide⟩) 122 (⟨6772033,11059200,by decide,by decide⟩ : ℚ) (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1533_0_0v (by simp) n1533_0_0t5
private theorem n1533_0_0j6 : SpanFeatureComponent (atomOwner ⟨1533,by decide⟩) 122 (⟨6772033,11059200,by decide,by decide⟩ : ℚ) (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1533_0_0v (fun _ => activeSpan122) n1533_0_0t6
private theorem n1533_0_0j7 : SpanFeatureComponent (atomOwner ⟨1533,by decide⟩) 122 (⟨6772033,11059200,by decide,by decide⟩ : ℚ) (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1533_0_0v (by simp) n1533_0_0t7
private theorem n1533_0_0j8 : SpanFeatureComponent (atomOwner ⟨1533,by decide⟩) 122 (⟨6772033,11059200,by decide,by decide⟩ : ℚ) (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1533_0_0v (by simp) n1533_0_0t8
private theorem n1533_0_0j9 : SpanFeatureComponent (atomOwner ⟨1533,by decide⟩) 122 (⟨6772033,11059200,by decide,by decide⟩ : ℚ) (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1533_0_0v (by simp) n1533_0_0t9
private theorem n1533_0_0j4 : SpanFeatureComponent (atomOwner ⟨1533,by decide⟩) 122 (⟨6772033,11059200,by decide,by decide⟩ : ℚ) (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1533_valid endpointValue1534_valid endpointPass1533_4
private theorem n1533_0_0j10 : SpanFeatureComponent (atomOwner ⟨1533,by decide⟩) 122 (⟨6772033,11059200,by decide,by decide⟩ : ℚ) (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1533_valid endpointValue1534_valid endpointPass1533_10
theorem atomReplay1533 : Numerics.SpanFeatureBounds (atomOwner ⟨1533,by decide⟩) (atomSpan ⟨1533,by decide⟩) (atomLeft ⟨1533,by decide⟩) (atomRight ⟨1533,by decide⟩) := by
  have hs : atomSpan ⟨1533,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1533,by decide⟩ = (⟨6772033,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1533,by decide⟩ = (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1533_0_0j0
  · exact n1533_0_0j1
  · exact n1533_0_0j2
  · exact n1533_0_0j3
  · exact n1533_0_0j4
  · exact n1533_0_0j5
  · exact n1533_0_0j6
  · exact n1533_0_0j7
  · exact n1533_0_0j8
  · exact n1533_0_0j9
  · exact n1533_0_0j10
private theorem n1534_0_0j0 : SpanFeatureComponent (atomOwner ⟨1534,by decide⟩) 122 (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) (⟨16053249,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1534_0_0v (by simp) n1534_0_0t0
private theorem n1534_0_0j1 : SpanFeatureComponent (atomOwner ⟨1534,by decide⟩) 122 (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) (⟨16053249,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1534_0_0v (by simp) n1534_0_0t1
private theorem n1534_0_0j2 : SpanFeatureComponent (atomOwner ⟨1534,by decide⟩) 122 (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) (⟨16053249,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1534_0_0v (by simp) n1534_0_0t2
private theorem n1534_0_0j3 : SpanFeatureComponent (atomOwner ⟨1534,by decide⟩) 122 (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) (⟨16053249,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1534_0_0v (by simp) n1534_0_0t3
private theorem n1534_0_0j5 : SpanFeatureComponent (atomOwner ⟨1534,by decide⟩) 122 (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) (⟨16053249,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1534_0_0v (by simp) n1534_0_0t5
private theorem n1534_0_0j6 : SpanFeatureComponent (atomOwner ⟨1534,by decide⟩) 122 (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) (⟨16053249,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1534_0_0v (fun _ => activeSpan122) n1534_0_0t6
private theorem n1534_0_0j7 : SpanFeatureComponent (atomOwner ⟨1534,by decide⟩) 122 (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) (⟨16053249,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1534_0_0v (by simp) n1534_0_0t7
private theorem n1534_0_0j8 : SpanFeatureComponent (atomOwner ⟨1534,by decide⟩) 122 (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) (⟨16053249,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1534_0_0v (by simp) n1534_0_0t8
private theorem n1534_0_0j9 : SpanFeatureComponent (atomOwner ⟨1534,by decide⟩) 122 (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) (⟨16053249,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1534_0_0v (by simp) n1534_0_0t9
private theorem n1534_0_0j4 : SpanFeatureComponent (atomOwner ⟨1534,by decide⟩) 122 (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) (⟨16053249,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1534_valid endpointValue1535_valid endpointPass1534_4
private theorem n1534_0_0j10 : SpanFeatureComponent (atomOwner ⟨1534,by decide⟩) 122 (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) (⟨16053249,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1534_valid endpointValue1535_valid endpointPass1534_10
theorem atomReplay1534 : Numerics.SpanFeatureBounds (atomOwner ⟨1534,by decide⟩) (atomSpan ⟨1534,by decide⟩) (atomLeft ⟨1534,by decide⟩) (atomRight ⟨1534,by decide⟩) := by
  have hs : atomSpan ⟨1534,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1534,by decide⟩ = (⟨3467391319,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1534,by decide⟩ = (⟨16053249,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1534_0_0j0
  · exact n1534_0_0j1
  · exact n1534_0_0j2
  · exact n1534_0_0j3
  · exact n1534_0_0j4
  · exact n1534_0_0j5
  · exact n1534_0_0j6
  · exact n1534_0_0j7
  · exact n1534_0_0j8
  · exact n1534_0_0j9
  · exact n1534_0_0j10
private theorem n1535_0_0j0 : SpanFeatureComponent (atomOwner ⟨1535,by decide⟩) 122 (⟨16053249,26214400,by decide,by decide⟩ : ℚ) (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1535_0_0v (by simp) n1535_0_0t0
private theorem n1535_0_0j1 : SpanFeatureComponent (atomOwner ⟨1535,by decide⟩) 122 (⟨16053249,26214400,by decide,by decide⟩ : ℚ) (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1535_0_0v (by simp) n1535_0_0t1
private theorem n1535_0_0j2 : SpanFeatureComponent (atomOwner ⟨1535,by decide⟩) 122 (⟨16053249,26214400,by decide,by decide⟩ : ℚ) (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1535_0_0v (by simp) n1535_0_0t2
private theorem n1535_0_0j3 : SpanFeatureComponent (atomOwner ⟨1535,by decide⟩) 122 (⟨16053249,26214400,by decide,by decide⟩ : ℚ) (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1535_0_0v (by simp) n1535_0_0t3
private theorem n1535_0_0j5 : SpanFeatureComponent (atomOwner ⟨1535,by decide⟩) 122 (⟨16053249,26214400,by decide,by decide⟩ : ℚ) (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1535_0_0v (by simp) n1535_0_0t5
private theorem n1535_0_0j6 : SpanFeatureComponent (atomOwner ⟨1535,by decide⟩) 122 (⟨16053249,26214400,by decide,by decide⟩ : ℚ) (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1535_0_0v (fun _ => activeSpan122) n1535_0_0t6
private theorem n1535_0_0j7 : SpanFeatureComponent (atomOwner ⟨1535,by decide⟩) 122 (⟨16053249,26214400,by decide,by decide⟩ : ℚ) (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1535_0_0v (by simp) n1535_0_0t7
private theorem n1535_0_0j8 : SpanFeatureComponent (atomOwner ⟨1535,by decide⟩) 122 (⟨16053249,26214400,by decide,by decide⟩ : ℚ) (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1535_0_0v (by simp) n1535_0_0t8
private theorem n1535_0_0j9 : SpanFeatureComponent (atomOwner ⟨1535,by decide⟩) 122 (⟨16053249,26214400,by decide,by decide⟩ : ℚ) (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1535_0_0v (by simp) n1535_0_0t9
private theorem n1535_0_0j4 : SpanFeatureComponent (atomOwner ⟨1535,by decide⟩) 122 (⟨16053249,26214400,by decide,by decide⟩ : ℚ) (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1535_valid endpointValue1536_valid endpointPass1535_4
private theorem n1535_0_0j10 : SpanFeatureComponent (atomOwner ⟨1535,by decide⟩) 122 (⟨16053249,26214400,by decide,by decide⟩ : ℚ) (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1535_valid endpointValue1536_valid endpointPass1535_10
theorem atomReplay1535 : Numerics.SpanFeatureBounds (atomOwner ⟨1535,by decide⟩) (atomSpan ⟨1535,by decide⟩) (atomLeft ⟨1535,by decide⟩) (atomRight ⟨1535,by decide⟩) := by
  have hs : atomSpan ⟨1535,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1535,by decide⟩ = (⟨16053249,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1535,by decide⟩ = (⟨693522457,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1535_0_0j0
  · exact n1535_0_0j1
  · exact n1535_0_0j2
  · exact n1535_0_0j3
  · exact n1535_0_0j4
  · exact n1535_0_0j5
  · exact n1535_0_0j6
  · exact n1535_0_0j7
  · exact n1535_0_0j8
  · exact n1535_0_0j9
  · exact n1535_0_0j10

theorem replayPart47 : CoversIndices AtomReplayed 1504 1536 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1504 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1504
  · intro h
    exact atomReplay1505
  · intro h
    exact atomReplay1506
  · intro h
    exact atomReplay1507
  · intro h
    exact atomReplay1508
  · intro h
    exact atomReplay1509
  · intro h
    exact atomReplay1510
  · intro h
    exact atomReplay1511
  · intro h
    exact atomReplay1512
  · intro h
    exact atomReplay1513
  · intro h
    exact atomReplay1514
  · intro h
    exact atomReplay1515
  · intro h
    exact atomReplay1516
  · intro h
    exact atomReplay1517
  · intro h
    exact atomReplay1518
  · intro h
    exact atomReplay1519
  · intro h
    exact atomReplay1520
  · intro h
    exact atomReplay1521
  · intro h
    exact atomReplay1522
  · intro h
    exact atomReplay1523
  · intro h
    exact atomReplay1524
  · intro h
    exact atomReplay1525
  · intro h
    exact atomReplay1526
  · intro h
    exact atomReplay1527
  · intro h
    exact atomReplay1528
  · intro h
    exact atomReplay1529
  · intro h
    exact atomReplay1530
  · intro h
    exact atomReplay1531
  · intro h
    exact atomReplay1532
  · intro h
    exact atomReplay1533
  · intro h
    exact atomReplay1534
  · intro h
    exact atomReplay1535
end Frankl.CertificateFeature
