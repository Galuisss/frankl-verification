import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part337
import Frankl.CertificateFeatureReplay.Part335
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10784_0_0j0 : SpanFeatureComponent (atomOwner ⟨10784,by decide⟩) 137 (⟨488030653,707788800,by decide,by decide⟩ : ℚ) (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10784_0_0v (by simp) n10784_0_0t0
private theorem n10784_0_0j1 : SpanFeatureComponent (atomOwner ⟨10784,by decide⟩) 137 (⟨488030653,707788800,by decide,by decide⟩ : ℚ) (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10784_0_0v (by simp) n10784_0_0t1
private theorem n10784_0_0j2 : SpanFeatureComponent (atomOwner ⟨10784,by decide⟩) 137 (⟨488030653,707788800,by decide,by decide⟩ : ℚ) (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10784_0_0v (by simp) n10784_0_0t2
private theorem n10784_0_0j3 : SpanFeatureComponent (atomOwner ⟨10784,by decide⟩) 137 (⟨488030653,707788800,by decide,by decide⟩ : ℚ) (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10784_0_0v (by simp) n10784_0_0t3
private theorem n10784_0_0j5 : SpanFeatureComponent (atomOwner ⟨10784,by decide⟩) 137 (⟨488030653,707788800,by decide,by decide⟩ : ℚ) (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10784_0_0v (by simp) n10784_0_0t5
private theorem n10784_0_0j6 : SpanFeatureComponent (atomOwner ⟨10784,by decide⟩) 137 (⟨488030653,707788800,by decide,by decide⟩ : ℚ) (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10784_0_0v (fun _ => activeSpan137) n10784_0_0t6
private theorem n10784_0_0j7 : SpanFeatureComponent (atomOwner ⟨10784,by decide⟩) 137 (⟨488030653,707788800,by decide,by decide⟩ : ℚ) (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10784_0_0v (by simp) n10784_0_0t7
private theorem n10784_0_0j8 : SpanFeatureComponent (atomOwner ⟨10784,by decide⟩) 137 (⟨488030653,707788800,by decide,by decide⟩ : ℚ) (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10784_0_0v (by simp) n10784_0_0t8
private theorem n10784_0_0j9 : SpanFeatureComponent (atomOwner ⟨10784,by decide⟩) 137 (⟨488030653,707788800,by decide,by decide⟩ : ℚ) (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10784_0_0v (by simp) n10784_0_0t9
private theorem n10784_0_0j4 : SpanFeatureComponent (atomOwner ⟨10784,by decide⟩) 137 (⟨488030653,707788800,by decide,by decide⟩ : ℚ) (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10784_valid endpointValue10785_valid endpointPass10784_4
private theorem n10784_0_0j10 : SpanFeatureComponent (atomOwner ⟨10784,by decide⟩) 137 (⟨488030653,707788800,by decide,by decide⟩ : ℚ) (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10784_valid endpointValue10785_valid endpointPass10784_10
theorem atomReplay10784 : Numerics.SpanFeatureBounds (atomOwner ⟨10784,by decide⟩) (atomSpan ⟨10784,by decide⟩) (atomLeft ⟨10784,by decide⟩) (atomRight ⟨10784,by decide⟩) := by
  have hs : atomSpan ⟨10784,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10784,by decide⟩ = (⟨488030653,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10784,by decide⟩ = (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10784_0_0j0
  · exact n10784_0_0j1
  · exact n10784_0_0j2
  · exact n10784_0_0j3
  · exact n10784_0_0j4
  · exact n10784_0_0j5
  · exact n10784_0_0j6
  · exact n10784_0_0j7
  · exact n10784_0_0j8
  · exact n10784_0_0j9
  · exact n10784_0_0j10
private theorem n10785_0_0j0 : SpanFeatureComponent (atomOwner ⟨10785,by decide⟩) 137 (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) (⟨56487,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10785_0_0v (by simp) n10785_0_0t0
private theorem n10785_0_0j1 : SpanFeatureComponent (atomOwner ⟨10785,by decide⟩) 137 (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) (⟨56487,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10785_0_0v (by simp) n10785_0_0t1
private theorem n10785_0_0j2 : SpanFeatureComponent (atomOwner ⟨10785,by decide⟩) 137 (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) (⟨56487,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10785_0_0v (by simp) n10785_0_0t2
private theorem n10785_0_0j3 : SpanFeatureComponent (atomOwner ⟨10785,by decide⟩) 137 (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) (⟨56487,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10785_0_0v (by simp) n10785_0_0t3
private theorem n10785_0_0j5 : SpanFeatureComponent (atomOwner ⟨10785,by decide⟩) 137 (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) (⟨56487,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10785_0_0v (by simp) n10785_0_0t5
private theorem n10785_0_0j6 : SpanFeatureComponent (atomOwner ⟨10785,by decide⟩) 137 (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) (⟨56487,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10785_0_0v (fun _ => activeSpan137) n10785_0_0t6
private theorem n10785_0_0j7 : SpanFeatureComponent (atomOwner ⟨10785,by decide⟩) 137 (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) (⟨56487,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10785_0_0v (by simp) n10785_0_0t7
private theorem n10785_0_0j8 : SpanFeatureComponent (atomOwner ⟨10785,by decide⟩) 137 (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) (⟨56487,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10785_0_0v (by simp) n10785_0_0t8
private theorem n10785_0_0j9 : SpanFeatureComponent (atomOwner ⟨10785,by decide⟩) 137 (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) (⟨56487,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10785_0_0v (by simp) n10785_0_0t9
private theorem n10785_0_0j4 : SpanFeatureComponent (atomOwner ⟨10785,by decide⟩) 137 (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) (⟨56487,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10785_valid endpointValue10786_valid endpointPass10785_4
private theorem n10785_0_0j10 : SpanFeatureComponent (atomOwner ⟨10785,by decide⟩) 137 (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) (⟨56487,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10785_valid endpointValue10786_valid endpointPass10785_10
theorem atomReplay10785 : Numerics.SpanFeatureBounds (atomOwner ⟨10785,by decide⟩) (atomSpan ⟨10785,by decide⟩) (atomLeft ⟨10785,by decide⟩) (atomRight ⟨10785,by decide⟩) := by
  have hs : atomSpan ⟨10785,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10785,by decide⟩ = (⟨3904313689,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10785,by decide⟩ = (⟨56487,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10785_0_0j0
  · exact n10785_0_0j1
  · exact n10785_0_0j2
  · exact n10785_0_0j3
  · exact n10785_0_0j4
  · exact n10785_0_0j5
  · exact n10785_0_0j6
  · exact n10785_0_0j7
  · exact n10785_0_0j8
  · exact n10785_0_0j9
  · exact n10785_0_0j10
private theorem n10786_0_0j0 : SpanFeatureComponent (atomOwner ⟨10786,by decide⟩) 137 (⟨56487,81920,by decide,by decide⟩ : ℚ) (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10786_0_0v (by simp) n10786_0_0t0
private theorem n10786_0_0j1 : SpanFeatureComponent (atomOwner ⟨10786,by decide⟩) 137 (⟨56487,81920,by decide,by decide⟩ : ℚ) (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10786_0_0v (by simp) n10786_0_0t1
private theorem n10786_0_0j2 : SpanFeatureComponent (atomOwner ⟨10786,by decide⟩) 137 (⟨56487,81920,by decide,by decide⟩ : ℚ) (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10786_0_0v (by simp) n10786_0_0t2
private theorem n10786_0_0j3 : SpanFeatureComponent (atomOwner ⟨10786,by decide⟩) 137 (⟨56487,81920,by decide,by decide⟩ : ℚ) (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10786_0_0v (by simp) n10786_0_0t3
private theorem n10786_0_0j5 : SpanFeatureComponent (atomOwner ⟨10786,by decide⟩) 137 (⟨56487,81920,by decide,by decide⟩ : ℚ) (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10786_0_0v (by simp) n10786_0_0t5
private theorem n10786_0_0j6 : SpanFeatureComponent (atomOwner ⟨10786,by decide⟩) 137 (⟨56487,81920,by decide,by decide⟩ : ℚ) (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10786_0_0v (fun _ => activeSpan137) n10786_0_0t6
private theorem n10786_0_0j7 : SpanFeatureComponent (atomOwner ⟨10786,by decide⟩) 137 (⟨56487,81920,by decide,by decide⟩ : ℚ) (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10786_0_0v (by simp) n10786_0_0t7
private theorem n10786_0_0j8 : SpanFeatureComponent (atomOwner ⟨10786,by decide⟩) 137 (⟨56487,81920,by decide,by decide⟩ : ℚ) (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10786_0_0v (by simp) n10786_0_0t8
private theorem n10786_0_0j9 : SpanFeatureComponent (atomOwner ⟨10786,by decide⟩) 137 (⟨56487,81920,by decide,by decide⟩ : ℚ) (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10786_0_0v (by simp) n10786_0_0t9
private theorem n10786_0_0j4 : SpanFeatureComponent (atomOwner ⟨10786,by decide⟩) 137 (⟨56487,81920,by decide,by decide⟩ : ℚ) (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10786_valid endpointValue10787_valid endpointPass10786_4
private theorem n10786_0_0j10 : SpanFeatureComponent (atomOwner ⟨10786,by decide⟩) 137 (⟨56487,81920,by decide,by decide⟩ : ℚ) (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10786_valid endpointValue10787_valid endpointPass10786_10
theorem atomReplay10786 : Numerics.SpanFeatureBounds (atomOwner ⟨10786,by decide⟩) (atomSpan ⟨10786,by decide⟩) (atomLeft ⟨10786,by decide⟩) (atomRight ⟨10786,by decide⟩) := by
  have hs : atomSpan ⟨10786,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10786,by decide⟩ = (⟨56487,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10786,by decide⟩ = (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10786_0_0j0
  · exact n10786_0_0j1
  · exact n10786_0_0j2
  · exact n10786_0_0j3
  · exact n10786_0_0j4
  · exact n10786_0_0j5
  · exact n10786_0_0j6
  · exact n10786_0_0j7
  · exact n10786_0_0j8
  · exact n10786_0_0j9
  · exact n10786_0_0j10
private theorem n10787_0_0j0 : SpanFeatureComponent (atomOwner ⟨10787,by decide⟩) 137 (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) (⟨488064347,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10787_0_0v (by simp) n10787_0_0t0
private theorem n10787_0_0j1 : SpanFeatureComponent (atomOwner ⟨10787,by decide⟩) 137 (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) (⟨488064347,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10787_0_0v (by simp) n10787_0_0t1
private theorem n10787_0_0j2 : SpanFeatureComponent (atomOwner ⟨10787,by decide⟩) 137 (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) (⟨488064347,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10787_0_0v (by simp) n10787_0_0t2
private theorem n10787_0_0j3 : SpanFeatureComponent (atomOwner ⟨10787,by decide⟩) 137 (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) (⟨488064347,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10787_0_0v (by simp) n10787_0_0t3
private theorem n10787_0_0j5 : SpanFeatureComponent (atomOwner ⟨10787,by decide⟩) 137 (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) (⟨488064347,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10787_0_0v (by simp) n10787_0_0t5
private theorem n10787_0_0j6 : SpanFeatureComponent (atomOwner ⟨10787,by decide⟩) 137 (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) (⟨488064347,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10787_0_0v (fun _ => activeSpan137) n10787_0_0t6
private theorem n10787_0_0j7 : SpanFeatureComponent (atomOwner ⟨10787,by decide⟩) 137 (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) (⟨488064347,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10787_0_0v (by simp) n10787_0_0t7
private theorem n10787_0_0j8 : SpanFeatureComponent (atomOwner ⟨10787,by decide⟩) 137 (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) (⟨488064347,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10787_0_0v (by simp) n10787_0_0t8
private theorem n10787_0_0j9 : SpanFeatureComponent (atomOwner ⟨10787,by decide⟩) 137 (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) (⟨488064347,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10787_0_0v (by simp) n10787_0_0t9
private theorem n10787_0_0j4 : SpanFeatureComponent (atomOwner ⟨10787,by decide⟩) 137 (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) (⟨488064347,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10787_valid endpointValue10788_valid endpointPass10787_4
private theorem n10787_0_0j10 : SpanFeatureComponent (atomOwner ⟨10787,by decide⟩) 137 (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) (⟨488064347,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10787_valid endpointValue10788_valid endpointPass10787_10
theorem atomReplay10787 : Numerics.SpanFeatureBounds (atomOwner ⟨10787,by decide⟩) (atomSpan ⟨10787,by decide⟩) (atomLeft ⟨10787,by decide⟩) (atomRight ⟨10787,by decide⟩) := by
  have hs : atomSpan ⟨10787,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10787,by decide⟩ = (⟨3904448471,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10787,by decide⟩ = (⟨488064347,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10787_0_0j0
  · exact n10787_0_0j1
  · exact n10787_0_0j2
  · exact n10787_0_0j3
  · exact n10787_0_0j4
  · exact n10787_0_0j5
  · exact n10787_0_0j6
  · exact n10787_0_0j7
  · exact n10787_0_0j8
  · exact n10787_0_0j9
  · exact n10787_0_0j10
private theorem n10788_0_0j0 : SpanFeatureComponent (atomOwner ⟨10788,by decide⟩) 137 (⟨488064347,707788800,by decide,by decide⟩ : ℚ) (⟨144614087,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10788_0_0v (by simp) n10788_0_0t0
private theorem n10788_0_0j1 : SpanFeatureComponent (atomOwner ⟨10788,by decide⟩) 137 (⟨488064347,707788800,by decide,by decide⟩ : ℚ) (⟨144614087,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10788_0_0v (by simp) n10788_0_0t1
private theorem n10788_0_0j2 : SpanFeatureComponent (atomOwner ⟨10788,by decide⟩) 137 (⟨488064347,707788800,by decide,by decide⟩ : ℚ) (⟨144614087,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10788_0_0v (by simp) n10788_0_0t2
private theorem n10788_0_0j3 : SpanFeatureComponent (atomOwner ⟨10788,by decide⟩) 137 (⟨488064347,707788800,by decide,by decide⟩ : ℚ) (⟨144614087,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10788_0_0v (by simp) n10788_0_0t3
private theorem n10788_0_0j5 : SpanFeatureComponent (atomOwner ⟨10788,by decide⟩) 137 (⟨488064347,707788800,by decide,by decide⟩ : ℚ) (⟨144614087,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10788_0_0v (by simp) n10788_0_0t5
private theorem n10788_0_0j6 : SpanFeatureComponent (atomOwner ⟨10788,by decide⟩) 137 (⟨488064347,707788800,by decide,by decide⟩ : ℚ) (⟨144614087,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10788_0_0v (fun _ => activeSpan137) n10788_0_0t6
private theorem n10788_0_0j7 : SpanFeatureComponent (atomOwner ⟨10788,by decide⟩) 137 (⟨488064347,707788800,by decide,by decide⟩ : ℚ) (⟨144614087,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10788_0_0v (by simp) n10788_0_0t7
private theorem n10788_0_0j8 : SpanFeatureComponent (atomOwner ⟨10788,by decide⟩) 137 (⟨488064347,707788800,by decide,by decide⟩ : ℚ) (⟨144614087,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10788_0_0v (by simp) n10788_0_0t8
private theorem n10788_0_0j9 : SpanFeatureComponent (atomOwner ⟨10788,by decide⟩) 137 (⟨488064347,707788800,by decide,by decide⟩ : ℚ) (⟨144614087,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10788_0_0v (by simp) n10788_0_0t9
private theorem n10788_0_0j4 : SpanFeatureComponent (atomOwner ⟨10788,by decide⟩) 137 (⟨488064347,707788800,by decide,by decide⟩ : ℚ) (⟨144614087,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10788_valid endpointValue10789_valid endpointPass10788_4
private theorem n10788_0_0j10 : SpanFeatureComponent (atomOwner ⟨10788,by decide⟩) 137 (⟨488064347,707788800,by decide,by decide⟩ : ℚ) (⟨144614087,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10788_valid endpointValue10789_valid endpointPass10788_10
theorem atomReplay10788 : Numerics.SpanFeatureBounds (atomOwner ⟨10788,by decide⟩) (atomSpan ⟨10788,by decide⟩) (atomLeft ⟨10788,by decide⟩) (atomRight ⟨10788,by decide⟩) := by
  have hs : atomSpan ⟨10788,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10788,by decide⟩ = (⟨488064347,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10788,by decide⟩ = (⟨144614087,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10788_0_0j0
  · exact n10788_0_0j1
  · exact n10788_0_0j2
  · exact n10788_0_0j3
  · exact n10788_0_0j4
  · exact n10788_0_0j5
  · exact n10788_0_0j6
  · exact n10788_0_0j7
  · exact n10788_0_0j8
  · exact n10788_0_0j9
  · exact n10788_0_0j10
private theorem n10789_0_0j0 : SpanFeatureComponent (atomOwner ⟨10789,by decide⟩) 137 (⟨144614087,209715200,by decide,by decide⟩ : ℚ) (⟨61010081,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10789_0_0v (by simp) n10789_0_0t0
private theorem n10789_0_0j1 : SpanFeatureComponent (atomOwner ⟨10789,by decide⟩) 137 (⟨144614087,209715200,by decide,by decide⟩ : ℚ) (⟨61010081,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10789_0_0v (by simp) n10789_0_0t1
private theorem n10789_0_0j2 : SpanFeatureComponent (atomOwner ⟨10789,by decide⟩) 137 (⟨144614087,209715200,by decide,by decide⟩ : ℚ) (⟨61010081,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10789_0_0v (by simp) n10789_0_0t2
private theorem n10789_0_0j3 : SpanFeatureComponent (atomOwner ⟨10789,by decide⟩) 137 (⟨144614087,209715200,by decide,by decide⟩ : ℚ) (⟨61010081,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10789_0_0v (by simp) n10789_0_0t3
private theorem n10789_0_0j5 : SpanFeatureComponent (atomOwner ⟨10789,by decide⟩) 137 (⟨144614087,209715200,by decide,by decide⟩ : ℚ) (⟨61010081,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10789_0_0v (by simp) n10789_0_0t5
private theorem n10789_0_0j6 : SpanFeatureComponent (atomOwner ⟨10789,by decide⟩) 137 (⟨144614087,209715200,by decide,by decide⟩ : ℚ) (⟨61010081,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10789_0_0v (fun _ => activeSpan137) n10789_0_0t6
private theorem n10789_0_0j7 : SpanFeatureComponent (atomOwner ⟨10789,by decide⟩) 137 (⟨144614087,209715200,by decide,by decide⟩ : ℚ) (⟨61010081,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10789_0_0v (by simp) n10789_0_0t7
private theorem n10789_0_0j8 : SpanFeatureComponent (atomOwner ⟨10789,by decide⟩) 137 (⟨144614087,209715200,by decide,by decide⟩ : ℚ) (⟨61010081,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10789_0_0v (by simp) n10789_0_0t8
private theorem n10789_0_0j9 : SpanFeatureComponent (atomOwner ⟨10789,by decide⟩) 137 (⟨144614087,209715200,by decide,by decide⟩ : ℚ) (⟨61010081,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10789_0_0v (by simp) n10789_0_0t9
private theorem n10789_0_0j4 : SpanFeatureComponent (atomOwner ⟨10789,by decide⟩) 137 (⟨144614087,209715200,by decide,by decide⟩ : ℚ) (⟨61010081,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10789_valid endpointValue10790_valid endpointPass10789_4
private theorem n10789_0_0j10 : SpanFeatureComponent (atomOwner ⟨10789,by decide⟩) 137 (⟨144614087,209715200,by decide,by decide⟩ : ℚ) (⟨61010081,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10789_valid endpointValue10790_valid endpointPass10789_10
theorem atomReplay10789 : Numerics.SpanFeatureBounds (atomOwner ⟨10789,by decide⟩) (atomSpan ⟨10789,by decide⟩) (atomLeft ⟨10789,by decide⟩) (atomRight ⟨10789,by decide⟩) := by
  have hs : atomSpan ⟨10789,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10789,by decide⟩ = (⟨144614087,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10789,by decide⟩ = (⟨61010081,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10789_0_0j0
  · exact n10789_0_0j1
  · exact n10789_0_0j2
  · exact n10789_0_0j3
  · exact n10789_0_0j4
  · exact n10789_0_0j5
  · exact n10789_0_0j6
  · exact n10789_0_0j7
  · exact n10789_0_0j8
  · exact n10789_0_0j9
  · exact n10789_0_0j10
private theorem n10790_0_0j0 : SpanFeatureComponent (atomOwner ⟨10790,by decide⟩) 137 (⟨61010081,88473600,by decide,by decide⟩ : ℚ) (⟨156188371,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10790_0_0v (by simp) n10790_0_0t0
private theorem n10790_0_0j1 : SpanFeatureComponent (atomOwner ⟨10790,by decide⟩) 137 (⟨61010081,88473600,by decide,by decide⟩ : ℚ) (⟨156188371,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10790_0_0v (by simp) n10790_0_0t1
private theorem n10790_0_0j2 : SpanFeatureComponent (atomOwner ⟨10790,by decide⟩) 137 (⟨61010081,88473600,by decide,by decide⟩ : ℚ) (⟨156188371,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10790_0_0v (by simp) n10790_0_0t2
private theorem n10790_0_0j3 : SpanFeatureComponent (atomOwner ⟨10790,by decide⟩) 137 (⟨61010081,88473600,by decide,by decide⟩ : ℚ) (⟨156188371,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10790_0_0v (by simp) n10790_0_0t3
private theorem n10790_0_0j5 : SpanFeatureComponent (atomOwner ⟨10790,by decide⟩) 137 (⟨61010081,88473600,by decide,by decide⟩ : ℚ) (⟨156188371,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10790_0_0v (by simp) n10790_0_0t5
private theorem n10790_0_0j6 : SpanFeatureComponent (atomOwner ⟨10790,by decide⟩) 137 (⟨61010081,88473600,by decide,by decide⟩ : ℚ) (⟨156188371,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10790_0_0v (fun _ => activeSpan137) n10790_0_0t6
private theorem n10790_0_0j7 : SpanFeatureComponent (atomOwner ⟨10790,by decide⟩) 137 (⟨61010081,88473600,by decide,by decide⟩ : ℚ) (⟨156188371,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10790_0_0v (by simp) n10790_0_0t7
private theorem n10790_0_0j8 : SpanFeatureComponent (atomOwner ⟨10790,by decide⟩) 137 (⟨61010081,88473600,by decide,by decide⟩ : ℚ) (⟨156188371,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10790_0_0v (by simp) n10790_0_0t8
private theorem n10790_0_0j9 : SpanFeatureComponent (atomOwner ⟨10790,by decide⟩) 137 (⟨61010081,88473600,by decide,by decide⟩ : ℚ) (⟨156188371,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10790_0_0v (by simp) n10790_0_0t9
private theorem n10790_0_0j4 : SpanFeatureComponent (atomOwner ⟨10790,by decide⟩) 137 (⟨61010081,88473600,by decide,by decide⟩ : ℚ) (⟨156188371,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10790_valid endpointValue10791_valid endpointPass10790_4
private theorem n10790_0_0j10 : SpanFeatureComponent (atomOwner ⟨10790,by decide⟩) 137 (⟨61010081,88473600,by decide,by decide⟩ : ℚ) (⟨156188371,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10790_valid endpointValue10791_valid endpointPass10790_10
theorem atomReplay10790 : Numerics.SpanFeatureBounds (atomOwner ⟨10790,by decide⟩) (atomSpan ⟨10790,by decide⟩) (atomLeft ⟨10790,by decide⟩) (atomRight ⟨10790,by decide⟩) := by
  have hs : atomSpan ⟨10790,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10790,by decide⟩ = (⟨61010081,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10790,by decide⟩ = (⟨156188371,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10790_0_0j0
  · exact n10790_0_0j1
  · exact n10790_0_0j2
  · exact n10790_0_0j3
  · exact n10790_0_0j4
  · exact n10790_0_0j5
  · exact n10790_0_0j6
  · exact n10790_0_0j7
  · exact n10790_0_0j8
  · exact n10790_0_0j9
  · exact n10790_0_0j10
private theorem n10791_0_0j0 : SpanFeatureComponent (atomOwner ⟨10791,by decide⟩) 137 (⟨156188371,226492416,by decide,by decide⟩ : ℚ) (⟨18077651,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10791_0_0v (by simp) n10791_0_0t0
private theorem n10791_0_0j1 : SpanFeatureComponent (atomOwner ⟨10791,by decide⟩) 137 (⟨156188371,226492416,by decide,by decide⟩ : ℚ) (⟨18077651,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10791_0_0v (by simp) n10791_0_0t1
private theorem n10791_0_0j2 : SpanFeatureComponent (atomOwner ⟨10791,by decide⟩) 137 (⟨156188371,226492416,by decide,by decide⟩ : ℚ) (⟨18077651,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10791_0_0v (by simp) n10791_0_0t2
private theorem n10791_0_0j3 : SpanFeatureComponent (atomOwner ⟨10791,by decide⟩) 137 (⟨156188371,226492416,by decide,by decide⟩ : ℚ) (⟨18077651,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10791_0_0v (by simp) n10791_0_0t3
private theorem n10791_0_0j5 : SpanFeatureComponent (atomOwner ⟨10791,by decide⟩) 137 (⟨156188371,226492416,by decide,by decide⟩ : ℚ) (⟨18077651,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10791_0_0v (by simp) n10791_0_0t5
private theorem n10791_0_0j6 : SpanFeatureComponent (atomOwner ⟨10791,by decide⟩) 137 (⟨156188371,226492416,by decide,by decide⟩ : ℚ) (⟨18077651,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10791_0_0v (fun _ => activeSpan137) n10791_0_0t6
private theorem n10791_0_0j7 : SpanFeatureComponent (atomOwner ⟨10791,by decide⟩) 137 (⟨156188371,226492416,by decide,by decide⟩ : ℚ) (⟨18077651,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10791_0_0v (by simp) n10791_0_0t7
private theorem n10791_0_0j8 : SpanFeatureComponent (atomOwner ⟨10791,by decide⟩) 137 (⟨156188371,226492416,by decide,by decide⟩ : ℚ) (⟨18077651,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10791_0_0v (by simp) n10791_0_0t8
private theorem n10791_0_0j9 : SpanFeatureComponent (atomOwner ⟨10791,by decide⟩) 137 (⟨156188371,226492416,by decide,by decide⟩ : ℚ) (⟨18077651,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10791_0_0v (by simp) n10791_0_0t9
private theorem n10791_0_0j4 : SpanFeatureComponent (atomOwner ⟨10791,by decide⟩) 137 (⟨156188371,226492416,by decide,by decide⟩ : ℚ) (⟨18077651,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10791_valid endpointValue10792_valid endpointPass10791_4
private theorem n10791_0_0j10 : SpanFeatureComponent (atomOwner ⟨10791,by decide⟩) 137 (⟨156188371,226492416,by decide,by decide⟩ : ℚ) (⟨18077651,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10791_valid endpointValue10792_valid endpointPass10791_10
theorem atomReplay10791 : Numerics.SpanFeatureBounds (atomOwner ⟨10791,by decide⟩) (atomSpan ⟨10791,by decide⟩) (atomLeft ⟨10791,by decide⟩) (atomRight ⟨10791,by decide⟩) := by
  have hs : atomSpan ⟨10791,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10791,by decide⟩ = (⟨156188371,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10791,by decide⟩ = (⟨18077651,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10791_0_0j0
  · exact n10791_0_0j1
  · exact n10791_0_0j2
  · exact n10791_0_0j3
  · exact n10791_0_0j4
  · exact n10791_0_0j5
  · exact n10791_0_0j6
  · exact n10791_0_0j7
  · exact n10791_0_0j8
  · exact n10791_0_0j9
  · exact n10791_0_0j10
private theorem n10792_0_0j0 : SpanFeatureComponent (atomOwner ⟨10792,by decide⟩) 137 (⟨18077651,26214400,by decide,by decide⟩ : ℚ) (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10792_0_0v (by simp) n10792_0_0t0
private theorem n10792_0_0j1 : SpanFeatureComponent (atomOwner ⟨10792,by decide⟩) 137 (⟨18077651,26214400,by decide,by decide⟩ : ℚ) (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10792_0_0v (by simp) n10792_0_0t1
private theorem n10792_0_0j2 : SpanFeatureComponent (atomOwner ⟨10792,by decide⟩) 137 (⟨18077651,26214400,by decide,by decide⟩ : ℚ) (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10792_0_0v (by simp) n10792_0_0t2
private theorem n10792_0_0j3 : SpanFeatureComponent (atomOwner ⟨10792,by decide⟩) 137 (⟨18077651,26214400,by decide,by decide⟩ : ℚ) (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10792_0_0v (by simp) n10792_0_0t3
private theorem n10792_0_0j5 : SpanFeatureComponent (atomOwner ⟨10792,by decide⟩) 137 (⟨18077651,26214400,by decide,by decide⟩ : ℚ) (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10792_0_0v (by simp) n10792_0_0t5
private theorem n10792_0_0j6 : SpanFeatureComponent (atomOwner ⟨10792,by decide⟩) 137 (⟨18077651,26214400,by decide,by decide⟩ : ℚ) (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10792_0_0v (fun _ => activeSpan137) n10792_0_0t6
private theorem n10792_0_0j7 : SpanFeatureComponent (atomOwner ⟨10792,by decide⟩) 137 (⟨18077651,26214400,by decide,by decide⟩ : ℚ) (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10792_0_0v (by simp) n10792_0_0t7
private theorem n10792_0_0j8 : SpanFeatureComponent (atomOwner ⟨10792,by decide⟩) 137 (⟨18077651,26214400,by decide,by decide⟩ : ℚ) (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10792_0_0v (by simp) n10792_0_0t8
private theorem n10792_0_0j9 : SpanFeatureComponent (atomOwner ⟨10792,by decide⟩) 137 (⟨18077651,26214400,by decide,by decide⟩ : ℚ) (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10792_0_0v (by simp) n10792_0_0t9
private theorem n10792_0_0j4 : SpanFeatureComponent (atomOwner ⟨10792,by decide⟩) 137 (⟨18077651,26214400,by decide,by decide⟩ : ℚ) (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10792_valid endpointValue10793_valid endpointPass10792_4
private theorem n10792_0_0j10 : SpanFeatureComponent (atomOwner ⟨10792,by decide⟩) 137 (⟨18077651,26214400,by decide,by decide⟩ : ℚ) (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10792_valid endpointValue10793_valid endpointPass10792_10
theorem atomReplay10792 : Numerics.SpanFeatureBounds (atomOwner ⟨10792,by decide⟩) (atomSpan ⟨10792,by decide⟩) (atomLeft ⟨10792,by decide⟩) (atomRight ⟨10792,by decide⟩) := by
  have hs : atomSpan ⟨10792,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10792,by decide⟩ = (⟨18077651,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10792,by decide⟩ = (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10792_0_0j0
  · exact n10792_0_0j1
  · exact n10792_0_0j2
  · exact n10792_0_0j3
  · exact n10792_0_0j4
  · exact n10792_0_0j5
  · exact n10792_0_0j6
  · exact n10792_0_0j7
  · exact n10792_0_0j8
  · exact n10792_0_0j9
  · exact n10792_0_0j10
private theorem n10793_0_0j0 : SpanFeatureComponent (atomOwner ⟨10793,by decide⟩) 137 (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) (⟨931,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10793_0_0v (by simp) n10793_0_0t0
private theorem n10793_0_0j1 : SpanFeatureComponent (atomOwner ⟨10793,by decide⟩) 137 (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) (⟨931,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10793_0_0v (by simp) n10793_0_0t1
private theorem n10793_0_0j2 : SpanFeatureComponent (atomOwner ⟨10793,by decide⟩) 137 (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) (⟨931,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10793_0_0v (by simp) n10793_0_0t2
private theorem n10793_0_0j3 : SpanFeatureComponent (atomOwner ⟨10793,by decide⟩) 137 (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) (⟨931,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10793_0_0v (by simp) n10793_0_0t3
private theorem n10793_0_0j5 : SpanFeatureComponent (atomOwner ⟨10793,by decide⟩) 137 (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) (⟨931,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10793_0_0v (by simp) n10793_0_0t5
private theorem n10793_0_0j6 : SpanFeatureComponent (atomOwner ⟨10793,by decide⟩) 137 (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) (⟨931,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10793_0_0v (fun _ => activeSpan137) n10793_0_0t6
private theorem n10793_0_0j7 : SpanFeatureComponent (atomOwner ⟨10793,by decide⟩) 137 (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) (⟨931,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10793_0_0v (by simp) n10793_0_0t7
private theorem n10793_0_0j8 : SpanFeatureComponent (atomOwner ⟨10793,by decide⟩) 137 (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) (⟨931,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10793_0_0v (by simp) n10793_0_0t8
private theorem n10793_0_0j9 : SpanFeatureComponent (atomOwner ⟨10793,by decide⟩) 137 (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) (⟨931,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10793_0_0v (by simp) n10793_0_0t9
private theorem n10793_0_0j4 : SpanFeatureComponent (atomOwner ⟨10793,by decide⟩) 137 (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) (⟨931,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10793_valid endpointValue10794_valid endpointPass10793_4
private theorem n10793_0_0j10 : SpanFeatureComponent (atomOwner ⟨10793,by decide⟩) 137 (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) (⟨931,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10793_valid endpointValue10794_valid endpointPass10793_10
theorem atomReplay10793 : Numerics.SpanFeatureBounds (atomOwner ⟨10793,by decide⟩) (atomSpan ⟨10793,by decide⟩) (atomLeft ⟨10793,by decide⟩) (atomRight ⟨10793,by decide⟩) := by
  have hs : atomSpan ⟨10793,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10793,by decide⟩ = (⟨3904835201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10793,by decide⟩ = (⟨931,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10793_0_0j0
  · exact n10793_0_0j1
  · exact n10793_0_0j2
  · exact n10793_0_0j3
  · exact n10793_0_0j4
  · exact n10793_0_0j5
  · exact n10793_0_0j6
  · exact n10793_0_0j7
  · exact n10793_0_0j8
  · exact n10793_0_0j9
  · exact n10793_0_0j10
private theorem n10794_0_0j0 : SpanFeatureComponent (atomOwner ⟨10794,by decide⟩) 137 (⟨931,1350,by decide,by decide⟩ : ℚ) (⟨144628077,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10794_0_0v (by simp) n10794_0_0t0
private theorem n10794_0_0j1 : SpanFeatureComponent (atomOwner ⟨10794,by decide⟩) 137 (⟨931,1350,by decide,by decide⟩ : ℚ) (⟨144628077,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10794_0_0v (by simp) n10794_0_0t1
private theorem n10794_0_0j2 : SpanFeatureComponent (atomOwner ⟨10794,by decide⟩) 137 (⟨931,1350,by decide,by decide⟩ : ℚ) (⟨144628077,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10794_0_0v (by simp) n10794_0_0t2
private theorem n10794_0_0j3 : SpanFeatureComponent (atomOwner ⟨10794,by decide⟩) 137 (⟨931,1350,by decide,by decide⟩ : ℚ) (⟨144628077,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10794_0_0v (by simp) n10794_0_0t3
private theorem n10794_0_0j5 : SpanFeatureComponent (atomOwner ⟨10794,by decide⟩) 137 (⟨931,1350,by decide,by decide⟩ : ℚ) (⟨144628077,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10794_0_0v (by simp) n10794_0_0t5
private theorem n10794_0_0j6 : SpanFeatureComponent (atomOwner ⟨10794,by decide⟩) 137 (⟨931,1350,by decide,by decide⟩ : ℚ) (⟨144628077,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10794_0_0v (fun _ => activeSpan137) n10794_0_0t6
private theorem n10794_0_0j7 : SpanFeatureComponent (atomOwner ⟨10794,by decide⟩) 137 (⟨931,1350,by decide,by decide⟩ : ℚ) (⟨144628077,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10794_0_0v (by simp) n10794_0_0t7
private theorem n10794_0_0j8 : SpanFeatureComponent (atomOwner ⟨10794,by decide⟩) 137 (⟨931,1350,by decide,by decide⟩ : ℚ) (⟨144628077,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10794_0_0v (by simp) n10794_0_0t8
private theorem n10794_0_0j9 : SpanFeatureComponent (atomOwner ⟨10794,by decide⟩) 137 (⟨931,1350,by decide,by decide⟩ : ℚ) (⟨144628077,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10794_0_0v (by simp) n10794_0_0t9
private theorem n10794_0_0j4 : SpanFeatureComponent (atomOwner ⟨10794,by decide⟩) 137 (⟨931,1350,by decide,by decide⟩ : ℚ) (⟨144628077,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10794_valid endpointValue10795_valid endpointPass10794_4
private theorem n10794_0_0j10 : SpanFeatureComponent (atomOwner ⟨10794,by decide⟩) 137 (⟨931,1350,by decide,by decide⟩ : ℚ) (⟨144628077,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10794_valid endpointValue10795_valid endpointPass10794_10
theorem atomReplay10794 : Numerics.SpanFeatureBounds (atomOwner ⟨10794,by decide⟩) (atomSpan ⟨10794,by decide⟩) (atomLeft ⟨10794,by decide⟩) (atomRight ⟨10794,by decide⟩) := by
  have hs : atomSpan ⟨10794,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10794,by decide⟩ = (⟨931,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10794,by decide⟩ = (⟨144628077,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10794_0_0j0
  · exact n10794_0_0j1
  · exact n10794_0_0j2
  · exact n10794_0_0j3
  · exact n10794_0_0j4
  · exact n10794_0_0j5
  · exact n10794_0_0j6
  · exact n10794_0_0j7
  · exact n10794_0_0j8
  · exact n10794_0_0j9
  · exact n10794_0_0j10
private theorem n10795_0_0j0 : SpanFeatureComponent (atomOwner ⟨10795,by decide⟩) 137 (⟨144628077,209715200,by decide,by decide⟩ : ℚ) (⟨97625459,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10795_0_0v (by simp) n10795_0_0t0
private theorem n10795_0_0j1 : SpanFeatureComponent (atomOwner ⟨10795,by decide⟩) 137 (⟨144628077,209715200,by decide,by decide⟩ : ℚ) (⟨97625459,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10795_0_0v (by simp) n10795_0_0t1
private theorem n10795_0_0j2 : SpanFeatureComponent (atomOwner ⟨10795,by decide⟩) 137 (⟨144628077,209715200,by decide,by decide⟩ : ℚ) (⟨97625459,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10795_0_0v (by simp) n10795_0_0t2
private theorem n10795_0_0j3 : SpanFeatureComponent (atomOwner ⟨10795,by decide⟩) 137 (⟨144628077,209715200,by decide,by decide⟩ : ℚ) (⟨97625459,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10795_0_0v (by simp) n10795_0_0t3
private theorem n10795_0_0j5 : SpanFeatureComponent (atomOwner ⟨10795,by decide⟩) 137 (⟨144628077,209715200,by decide,by decide⟩ : ℚ) (⟨97625459,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10795_0_0v (by simp) n10795_0_0t5
private theorem n10795_0_0j6 : SpanFeatureComponent (atomOwner ⟨10795,by decide⟩) 137 (⟨144628077,209715200,by decide,by decide⟩ : ℚ) (⟨97625459,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10795_0_0v (fun _ => activeSpan137) n10795_0_0t6
private theorem n10795_0_0j7 : SpanFeatureComponent (atomOwner ⟨10795,by decide⟩) 137 (⟨144628077,209715200,by decide,by decide⟩ : ℚ) (⟨97625459,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10795_0_0v (by simp) n10795_0_0t7
private theorem n10795_0_0j8 : SpanFeatureComponent (atomOwner ⟨10795,by decide⟩) 137 (⟨144628077,209715200,by decide,by decide⟩ : ℚ) (⟨97625459,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10795_0_0v (by simp) n10795_0_0t8
private theorem n10795_0_0j9 : SpanFeatureComponent (atomOwner ⟨10795,by decide⟩) 137 (⟨144628077,209715200,by decide,by decide⟩ : ℚ) (⟨97625459,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10795_0_0v (by simp) n10795_0_0t9
private theorem n10795_0_0j4 : SpanFeatureComponent (atomOwner ⟨10795,by decide⟩) 137 (⟨144628077,209715200,by decide,by decide⟩ : ℚ) (⟨97625459,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10795_valid endpointValue10796_valid endpointPass10795_4
private theorem n10795_0_0j10 : SpanFeatureComponent (atomOwner ⟨10795,by decide⟩) 137 (⟨144628077,209715200,by decide,by decide⟩ : ℚ) (⟨97625459,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10795_valid endpointValue10796_valid endpointPass10795_10
theorem atomReplay10795 : Numerics.SpanFeatureBounds (atomOwner ⟨10795,by decide⟩) (atomSpan ⟨10795,by decide⟩) (atomLeft ⟨10795,by decide⟩) (atomRight ⟨10795,by decide⟩) := by
  have hs : atomSpan ⟨10795,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10795,by decide⟩ = (⟨144628077,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10795,by decide⟩ = (⟨97625459,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10795_0_0j0
  · exact n10795_0_0j1
  · exact n10795_0_0j2
  · exact n10795_0_0j3
  · exact n10795_0_0j4
  · exact n10795_0_0j5
  · exact n10795_0_0j6
  · exact n10795_0_0j7
  · exact n10795_0_0j8
  · exact n10795_0_0j9
  · exact n10795_0_0j10
private theorem n10796_0_0j0 : SpanFeatureComponent (atomOwner ⟨10796,by decide⟩) 137 (⟨97625459,141557760,by decide,by decide⟩ : ℚ) (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10796_0_0v (by simp) n10796_0_0t0
private theorem n10796_0_0j1 : SpanFeatureComponent (atomOwner ⟨10796,by decide⟩) 137 (⟨97625459,141557760,by decide,by decide⟩ : ℚ) (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10796_0_0v (by simp) n10796_0_0t1
private theorem n10796_0_0j2 : SpanFeatureComponent (atomOwner ⟨10796,by decide⟩) 137 (⟨97625459,141557760,by decide,by decide⟩ : ℚ) (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10796_0_0v (by simp) n10796_0_0t2
private theorem n10796_0_0j3 : SpanFeatureComponent (atomOwner ⟨10796,by decide⟩) 137 (⟨97625459,141557760,by decide,by decide⟩ : ℚ) (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10796_0_0v (by simp) n10796_0_0t3
private theorem n10796_0_0j5 : SpanFeatureComponent (atomOwner ⟨10796,by decide⟩) 137 (⟨97625459,141557760,by decide,by decide⟩ : ℚ) (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10796_0_0v (by simp) n10796_0_0t5
private theorem n10796_0_0j6 : SpanFeatureComponent (atomOwner ⟨10796,by decide⟩) 137 (⟨97625459,141557760,by decide,by decide⟩ : ℚ) (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10796_0_0v (fun _ => activeSpan137) n10796_0_0t6
private theorem n10796_0_0j7 : SpanFeatureComponent (atomOwner ⟨10796,by decide⟩) 137 (⟨97625459,141557760,by decide,by decide⟩ : ℚ) (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10796_0_0v (by simp) n10796_0_0t7
private theorem n10796_0_0j8 : SpanFeatureComponent (atomOwner ⟨10796,by decide⟩) 137 (⟨97625459,141557760,by decide,by decide⟩ : ℚ) (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10796_0_0v (by simp) n10796_0_0t8
private theorem n10796_0_0j9 : SpanFeatureComponent (atomOwner ⟨10796,by decide⟩) 137 (⟨97625459,141557760,by decide,by decide⟩ : ℚ) (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10796_0_0v (by simp) n10796_0_0t9
private theorem n10796_0_0j4 : SpanFeatureComponent (atomOwner ⟨10796,by decide⟩) 137 (⟨97625459,141557760,by decide,by decide⟩ : ℚ) (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10796_valid endpointValue10797_valid endpointPass10796_4
private theorem n10796_0_0j10 : SpanFeatureComponent (atomOwner ⟨10796,by decide⟩) 137 (⟨97625459,141557760,by decide,by decide⟩ : ℚ) (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10796_valid endpointValue10797_valid endpointPass10796_10
theorem atomReplay10796 : Numerics.SpanFeatureBounds (atomOwner ⟨10796,by decide⟩) (atomSpan ⟨10796,by decide⟩) (atomLeft ⟨10796,by decide⟩) (atomRight ⟨10796,by decide⟩) := by
  have hs : atomSpan ⟨10796,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10796,by decide⟩ = (⟨97625459,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10796,by decide⟩ = (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10796_0_0j0
  · exact n10796_0_0j1
  · exact n10796_0_0j2
  · exact n10796_0_0j3
  · exact n10796_0_0j4
  · exact n10796_0_0j5
  · exact n10796_0_0j6
  · exact n10796_0_0j7
  · exact n10796_0_0j8
  · exact n10796_0_0j9
  · exact n10796_0_0j10
private theorem n10797_0_0j0 : SpanFeatureComponent (atomOwner ⟨10797,by decide⟩) 137 (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) (⟨2259917,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10797_0_0v (by simp) n10797_0_0t0
private theorem n10797_0_0j1 : SpanFeatureComponent (atomOwner ⟨10797,by decide⟩) 137 (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) (⟨2259917,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10797_0_0v (by simp) n10797_0_0t1
private theorem n10797_0_0j2 : SpanFeatureComponent (atomOwner ⟨10797,by decide⟩) 137 (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) (⟨2259917,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10797_0_0v (by simp) n10797_0_0t2
private theorem n10797_0_0j3 : SpanFeatureComponent (atomOwner ⟨10797,by decide⟩) 137 (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) (⟨2259917,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10797_0_0v (by simp) n10797_0_0t3
private theorem n10797_0_0j5 : SpanFeatureComponent (atomOwner ⟨10797,by decide⟩) 137 (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) (⟨2259917,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10797_0_0v (by simp) n10797_0_0t5
private theorem n10797_0_0j6 : SpanFeatureComponent (atomOwner ⟨10797,by decide⟩) 137 (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) (⟨2259917,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10797_0_0v (fun _ => activeSpan137) n10797_0_0t6
private theorem n10797_0_0j7 : SpanFeatureComponent (atomOwner ⟨10797,by decide⟩) 137 (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) (⟨2259917,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10797_0_0v (by simp) n10797_0_0t7
private theorem n10797_0_0j8 : SpanFeatureComponent (atomOwner ⟨10797,by decide⟩) 137 (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) (⟨2259917,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10797_0_0v (by simp) n10797_0_0t8
private theorem n10797_0_0j9 : SpanFeatureComponent (atomOwner ⟨10797,by decide⟩) 137 (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) (⟨2259917,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10797_0_0v (by simp) n10797_0_0t9
private theorem n10797_0_0j4 : SpanFeatureComponent (atomOwner ⟨10797,by decide⟩) 137 (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) (⟨2259917,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10797_valid endpointValue10798_valid endpointPass10797_4
private theorem n10797_0_0j10 : SpanFeatureComponent (atomOwner ⟨10797,by decide⟩) 137 (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) (⟨2259917,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10797_valid endpointValue10798_valid endpointPass10797_10
theorem atomReplay10797 : Numerics.SpanFeatureBounds (atomOwner ⟨10797,by decide⟩) (atomSpan ⟨10797,by decide⟩) (atomLeft ⟨10797,by decide⟩) (atomRight ⟨10797,by decide⟩) := by
  have hs : atomSpan ⟨10797,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10797,by decide⟩ = (⟨3905077861,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10797,by decide⟩ = (⟨2259917,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10797_0_0j0
  · exact n10797_0_0j1
  · exact n10797_0_0j2
  · exact n10797_0_0j3
  · exact n10797_0_0j4
  · exact n10797_0_0j5
  · exact n10797_0_0j6
  · exact n10797_0_0j7
  · exact n10797_0_0j8
  · exact n10797_0_0j9
  · exact n10797_0_0j10
private theorem n10798_0_0j0 : SpanFeatureComponent (atomOwner ⟨10798,by decide⟩) 137 (⟨2259917,3276800,by decide,by decide⟩ : ℚ) (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10798_0_0v (by simp) n10798_0_0t0
private theorem n10798_0_0j1 : SpanFeatureComponent (atomOwner ⟨10798,by decide⟩) 137 (⟨2259917,3276800,by decide,by decide⟩ : ℚ) (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10798_0_0v (by simp) n10798_0_0t1
private theorem n10798_0_0j2 : SpanFeatureComponent (atomOwner ⟨10798,by decide⟩) 137 (⟨2259917,3276800,by decide,by decide⟩ : ℚ) (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10798_0_0v (by simp) n10798_0_0t2
private theorem n10798_0_0j3 : SpanFeatureComponent (atomOwner ⟨10798,by decide⟩) 137 (⟨2259917,3276800,by decide,by decide⟩ : ℚ) (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10798_0_0v (by simp) n10798_0_0t3
private theorem n10798_0_0j5 : SpanFeatureComponent (atomOwner ⟨10798,by decide⟩) 137 (⟨2259917,3276800,by decide,by decide⟩ : ℚ) (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10798_0_0v (by simp) n10798_0_0t5
private theorem n10798_0_0j6 : SpanFeatureComponent (atomOwner ⟨10798,by decide⟩) 137 (⟨2259917,3276800,by decide,by decide⟩ : ℚ) (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10798_0_0v (fun _ => activeSpan137) n10798_0_0t6
private theorem n10798_0_0j7 : SpanFeatureComponent (atomOwner ⟨10798,by decide⟩) 137 (⟨2259917,3276800,by decide,by decide⟩ : ℚ) (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10798_0_0v (by simp) n10798_0_0t7
private theorem n10798_0_0j8 : SpanFeatureComponent (atomOwner ⟨10798,by decide⟩) 137 (⟨2259917,3276800,by decide,by decide⟩ : ℚ) (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10798_0_0v (by simp) n10798_0_0t8
private theorem n10798_0_0j9 : SpanFeatureComponent (atomOwner ⟨10798,by decide⟩) 137 (⟨2259917,3276800,by decide,by decide⟩ : ℚ) (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10798_0_0v (by simp) n10798_0_0t9
private theorem n10798_0_0j4 : SpanFeatureComponent (atomOwner ⟨10798,by decide⟩) 137 (⟨2259917,3276800,by decide,by decide⟩ : ℚ) (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10798_valid endpointValue10799_valid endpointPass10798_4
private theorem n10798_0_0j10 : SpanFeatureComponent (atomOwner ⟨10798,by decide⟩) 137 (⟨2259917,3276800,by decide,by decide⟩ : ℚ) (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10798_valid endpointValue10799_valid endpointPass10798_10
theorem atomReplay10798 : Numerics.SpanFeatureBounds (atomOwner ⟨10798,by decide⟩) (atomSpan ⟨10798,by decide⟩) (atomLeft ⟨10798,by decide⟩) (atomRight ⟨10798,by decide⟩) := by
  have hs : atomSpan ⟨10798,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10798,by decide⟩ = (⟨2259917,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10798,by decide⟩ = (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10798_0_0j0
  · exact n10798_0_0j1
  · exact n10798_0_0j2
  · exact n10798_0_0j3
  · exact n10798_0_0j4
  · exact n10798_0_0j5
  · exact n10798_0_0j6
  · exact n10798_0_0j7
  · exact n10798_0_0j8
  · exact n10798_0_0j9
  · exact n10798_0_0j10
private theorem n10799_0_0j0 : SpanFeatureComponent (atomOwner ⟨10799,by decide⟩) 137 (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) (⟨488156453,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10799_0_0v (by simp) n10799_0_0t0
private theorem n10799_0_0j1 : SpanFeatureComponent (atomOwner ⟨10799,by decide⟩) 137 (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) (⟨488156453,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10799_0_0v (by simp) n10799_0_0t1
private theorem n10799_0_0j2 : SpanFeatureComponent (atomOwner ⟨10799,by decide⟩) 137 (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) (⟨488156453,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10799_0_0v (by simp) n10799_0_0t2
private theorem n10799_0_0j3 : SpanFeatureComponent (atomOwner ⟨10799,by decide⟩) 137 (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) (⟨488156453,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10799_0_0v (by simp) n10799_0_0t3
private theorem n10799_0_0j5 : SpanFeatureComponent (atomOwner ⟨10799,by decide⟩) 137 (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) (⟨488156453,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10799_0_0v (by simp) n10799_0_0t5
private theorem n10799_0_0j6 : SpanFeatureComponent (atomOwner ⟨10799,by decide⟩) 137 (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) (⟨488156453,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10799_0_0v (fun _ => activeSpan137) n10799_0_0t6
private theorem n10799_0_0j7 : SpanFeatureComponent (atomOwner ⟨10799,by decide⟩) 137 (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) (⟨488156453,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10799_0_0v (by simp) n10799_0_0t7
private theorem n10799_0_0j8 : SpanFeatureComponent (atomOwner ⟨10799,by decide⟩) 137 (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) (⟨488156453,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10799_0_0v (by simp) n10799_0_0t8
private theorem n10799_0_0j9 : SpanFeatureComponent (atomOwner ⟨10799,by decide⟩) 137 (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) (⟨488156453,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10799_0_0v (by simp) n10799_0_0t9
private theorem n10799_0_0j4 : SpanFeatureComponent (atomOwner ⟨10799,by decide⟩) 137 (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) (⟨488156453,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10799_valid endpointValue10800_valid endpointPass10799_4
private theorem n10799_0_0j10 : SpanFeatureComponent (atomOwner ⟨10799,by decide⟩) 137 (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) (⟨488156453,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10799_valid endpointValue10800_valid endpointPass10799_10
theorem atomReplay10799 : Numerics.SpanFeatureBounds (atomOwner ⟨10799,by decide⟩) (atomSpan ⟨10799,by decide⟩) (atomLeft ⟨10799,by decide⟩) (atomRight ⟨10799,by decide⟩) := by
  have hs : atomSpan ⟨10799,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10799,by decide⟩ = (⟨3905194499,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10799,by decide⟩ = (⟨488156453,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10799_0_0j0
  · exact n10799_0_0j1
  · exact n10799_0_0j2
  · exact n10799_0_0j3
  · exact n10799_0_0j4
  · exact n10799_0_0j5
  · exact n10799_0_0j6
  · exact n10799_0_0j7
  · exact n10799_0_0j8
  · exact n10799_0_0j9
  · exact n10799_0_0j10
private theorem n10800_0_0j0 : SpanFeatureComponent (atomOwner ⟨10800,by decide⟩) 137 (⟨488156453,707788800,by decide,by decide⟩ : ℚ) (⟨28928207,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10800_0_0v (by simp) n10800_0_0t0
private theorem n10800_0_0j1 : SpanFeatureComponent (atomOwner ⟨10800,by decide⟩) 137 (⟨488156453,707788800,by decide,by decide⟩ : ℚ) (⟨28928207,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10800_0_0v (by simp) n10800_0_0t1
private theorem n10800_0_0j2 : SpanFeatureComponent (atomOwner ⟨10800,by decide⟩) 137 (⟨488156453,707788800,by decide,by decide⟩ : ℚ) (⟨28928207,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10800_0_0v (by simp) n10800_0_0t2
private theorem n10800_0_0j3 : SpanFeatureComponent (atomOwner ⟨10800,by decide⟩) 137 (⟨488156453,707788800,by decide,by decide⟩ : ℚ) (⟨28928207,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10800_0_0v (by simp) n10800_0_0t3
private theorem n10800_0_0j5 : SpanFeatureComponent (atomOwner ⟨10800,by decide⟩) 137 (⟨488156453,707788800,by decide,by decide⟩ : ℚ) (⟨28928207,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10800_0_0v (by simp) n10800_0_0t5
private theorem n10800_0_0j6 : SpanFeatureComponent (atomOwner ⟨10800,by decide⟩) 137 (⟨488156453,707788800,by decide,by decide⟩ : ℚ) (⟨28928207,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10800_0_0v (fun _ => activeSpan137) n10800_0_0t6
private theorem n10800_0_0j7 : SpanFeatureComponent (atomOwner ⟨10800,by decide⟩) 137 (⟨488156453,707788800,by decide,by decide⟩ : ℚ) (⟨28928207,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10800_0_0v (by simp) n10800_0_0t7
private theorem n10800_0_0j8 : SpanFeatureComponent (atomOwner ⟨10800,by decide⟩) 137 (⟨488156453,707788800,by decide,by decide⟩ : ℚ) (⟨28928207,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10800_0_0v (by simp) n10800_0_0t8
private theorem n10800_0_0j9 : SpanFeatureComponent (atomOwner ⟨10800,by decide⟩) 137 (⟨488156453,707788800,by decide,by decide⟩ : ℚ) (⟨28928207,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10800_0_0v (by simp) n10800_0_0t9
private theorem n10800_0_0j4 : SpanFeatureComponent (atomOwner ⟨10800,by decide⟩) 137 (⟨488156453,707788800,by decide,by decide⟩ : ℚ) (⟨28928207,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10800_valid endpointValue10801_valid endpointPass10800_4
private theorem n10800_0_0j10 : SpanFeatureComponent (atomOwner ⟨10800,by decide⟩) 137 (⟨488156453,707788800,by decide,by decide⟩ : ℚ) (⟨28928207,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10800_valid endpointValue10801_valid endpointPass10800_10
theorem atomReplay10800 : Numerics.SpanFeatureBounds (atomOwner ⟨10800,by decide⟩) (atomSpan ⟨10800,by decide⟩) (atomLeft ⟨10800,by decide⟩) (atomRight ⟨10800,by decide⟩) := by
  have hs : atomSpan ⟨10800,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10800,by decide⟩ = (⟨488156453,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10800,by decide⟩ = (⟨28928207,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10800_0_0j0
  · exact n10800_0_0j1
  · exact n10800_0_0j2
  · exact n10800_0_0j3
  · exact n10800_0_0j4
  · exact n10800_0_0j5
  · exact n10800_0_0j6
  · exact n10800_0_0j7
  · exact n10800_0_0j8
  · exact n10800_0_0j9
  · exact n10800_0_0j10
private theorem n10801_0_0j0 : SpanFeatureComponent (atomOwner ⟨10801,by decide⟩) 137 (⟨28928207,41943040,by decide,by decide⟩ : ℚ) (⟨7627663,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10801_0_0v (by simp) n10801_0_0t0
private theorem n10801_0_0j1 : SpanFeatureComponent (atomOwner ⟨10801,by decide⟩) 137 (⟨28928207,41943040,by decide,by decide⟩ : ℚ) (⟨7627663,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10801_0_0v (by simp) n10801_0_0t1
private theorem n10801_0_0j2 : SpanFeatureComponent (atomOwner ⟨10801,by decide⟩) 137 (⟨28928207,41943040,by decide,by decide⟩ : ℚ) (⟨7627663,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10801_0_0v (by simp) n10801_0_0t2
private theorem n10801_0_0j3 : SpanFeatureComponent (atomOwner ⟨10801,by decide⟩) 137 (⟨28928207,41943040,by decide,by decide⟩ : ℚ) (⟨7627663,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10801_0_0v (by simp) n10801_0_0t3
private theorem n10801_0_0j5 : SpanFeatureComponent (atomOwner ⟨10801,by decide⟩) 137 (⟨28928207,41943040,by decide,by decide⟩ : ℚ) (⟨7627663,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10801_0_0v (by simp) n10801_0_0t5
private theorem n10801_0_0j6 : SpanFeatureComponent (atomOwner ⟨10801,by decide⟩) 137 (⟨28928207,41943040,by decide,by decide⟩ : ℚ) (⟨7627663,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10801_0_0v (fun _ => activeSpan137) n10801_0_0t6
private theorem n10801_0_0j7 : SpanFeatureComponent (atomOwner ⟨10801,by decide⟩) 137 (⟨28928207,41943040,by decide,by decide⟩ : ℚ) (⟨7627663,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10801_0_0v (by simp) n10801_0_0t7
private theorem n10801_0_0j8 : SpanFeatureComponent (atomOwner ⟨10801,by decide⟩) 137 (⟨28928207,41943040,by decide,by decide⟩ : ℚ) (⟨7627663,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10801_0_0v (by simp) n10801_0_0t8
private theorem n10801_0_0j9 : SpanFeatureComponent (atomOwner ⟨10801,by decide⟩) 137 (⟨28928207,41943040,by decide,by decide⟩ : ℚ) (⟨7627663,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10801_0_0v (by simp) n10801_0_0t9
private theorem n10801_0_0j4 : SpanFeatureComponent (atomOwner ⟨10801,by decide⟩) 137 (⟨28928207,41943040,by decide,by decide⟩ : ℚ) (⟨7627663,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10801_valid endpointValue10802_valid endpointPass10801_4
private theorem n10801_0_0j10 : SpanFeatureComponent (atomOwner ⟨10801,by decide⟩) 137 (⟨28928207,41943040,by decide,by decide⟩ : ℚ) (⟨7627663,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10801_valid endpointValue10802_valid endpointPass10801_10
theorem atomReplay10801 : Numerics.SpanFeatureBounds (atomOwner ⟨10801,by decide⟩) (atomSpan ⟨10801,by decide⟩) (atomLeft ⟨10801,by decide⟩) (atomRight ⟨10801,by decide⟩) := by
  have hs : atomSpan ⟨10801,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10801,by decide⟩ = (⟨28928207,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10801,by decide⟩ = (⟨7627663,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10801_0_0j0
  · exact n10801_0_0j1
  · exact n10801_0_0j2
  · exact n10801_0_0j3
  · exact n10801_0_0j4
  · exact n10801_0_0j5
  · exact n10801_0_0j6
  · exact n10801_0_0j7
  · exact n10801_0_0j8
  · exact n10801_0_0j9
  · exact n10801_0_0j10
private theorem n10802_0_0j0 : SpanFeatureComponent (atomOwner ⟨10802,by decide⟩) 137 (⟨7627663,11059200,by decide,by decide⟩ : ℚ) (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10802_0_0v (by simp) n10802_0_0t0
private theorem n10802_0_0j1 : SpanFeatureComponent (atomOwner ⟨10802,by decide⟩) 137 (⟨7627663,11059200,by decide,by decide⟩ : ℚ) (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10802_0_0v (by simp) n10802_0_0t1
private theorem n10802_0_0j2 : SpanFeatureComponent (atomOwner ⟨10802,by decide⟩) 137 (⟨7627663,11059200,by decide,by decide⟩ : ℚ) (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10802_0_0v (by simp) n10802_0_0t2
private theorem n10802_0_0j3 : SpanFeatureComponent (atomOwner ⟨10802,by decide⟩) 137 (⟨7627663,11059200,by decide,by decide⟩ : ℚ) (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10802_0_0v (by simp) n10802_0_0t3
private theorem n10802_0_0j5 : SpanFeatureComponent (atomOwner ⟨10802,by decide⟩) 137 (⟨7627663,11059200,by decide,by decide⟩ : ℚ) (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10802_0_0v (by simp) n10802_0_0t5
private theorem n10802_0_0j6 : SpanFeatureComponent (atomOwner ⟨10802,by decide⟩) 137 (⟨7627663,11059200,by decide,by decide⟩ : ℚ) (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10802_0_0v (fun _ => activeSpan137) n10802_0_0t6
private theorem n10802_0_0j7 : SpanFeatureComponent (atomOwner ⟨10802,by decide⟩) 137 (⟨7627663,11059200,by decide,by decide⟩ : ℚ) (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10802_0_0v (by simp) n10802_0_0t7
private theorem n10802_0_0j8 : SpanFeatureComponent (atomOwner ⟨10802,by decide⟩) 137 (⟨7627663,11059200,by decide,by decide⟩ : ℚ) (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10802_0_0v (by simp) n10802_0_0t8
private theorem n10802_0_0j9 : SpanFeatureComponent (atomOwner ⟨10802,by decide⟩) 137 (⟨7627663,11059200,by decide,by decide⟩ : ℚ) (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10802_0_0v (by simp) n10802_0_0t9
private theorem n10802_0_0j4 : SpanFeatureComponent (atomOwner ⟨10802,by decide⟩) 137 (⟨7627663,11059200,by decide,by decide⟩ : ℚ) (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10802_valid endpointValue10803_valid endpointPass10802_4
private theorem n10802_0_0j10 : SpanFeatureComponent (atomOwner ⟨10802,by decide⟩) 137 (⟨7627663,11059200,by decide,by decide⟩ : ℚ) (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10802_valid endpointValue10803_valid endpointPass10802_10
theorem atomReplay10802 : Numerics.SpanFeatureBounds (atomOwner ⟨10802,by decide⟩) (atomSpan ⟨10802,by decide⟩) (atomLeft ⟨10802,by decide⟩) (atomRight ⟨10802,by decide⟩) := by
  have hs : atomSpan ⟨10802,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10802,by decide⟩ = (⟨7627663,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10802,by decide⟩ = (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10802_0_0j0
  · exact n10802_0_0j1
  · exact n10802_0_0j2
  · exact n10802_0_0j3
  · exact n10802_0_0j4
  · exact n10802_0_0j5
  · exact n10802_0_0j6
  · exact n10802_0_0j7
  · exact n10802_0_0j8
  · exact n10802_0_0j9
  · exact n10802_0_0j10
private theorem n10803_0_0j0 : SpanFeatureComponent (atomOwner ⟨10803,by decide⟩) 137 (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) (⟨18080889,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10803_0_0v (by simp) n10803_0_0t0
private theorem n10803_0_0j1 : SpanFeatureComponent (atomOwner ⟨10803,by decide⟩) 137 (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) (⟨18080889,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10803_0_0v (by simp) n10803_0_0t1
private theorem n10803_0_0j2 : SpanFeatureComponent (atomOwner ⟨10803,by decide⟩) 137 (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) (⟨18080889,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10803_0_0v (by simp) n10803_0_0t2
private theorem n10803_0_0j3 : SpanFeatureComponent (atomOwner ⟨10803,by decide⟩) 137 (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) (⟨18080889,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10803_0_0v (by simp) n10803_0_0t3
private theorem n10803_0_0j5 : SpanFeatureComponent (atomOwner ⟨10803,by decide⟩) 137 (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) (⟨18080889,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10803_0_0v (by simp) n10803_0_0t5
private theorem n10803_0_0j6 : SpanFeatureComponent (atomOwner ⟨10803,by decide⟩) 137 (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) (⟨18080889,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10803_0_0v (fun _ => activeSpan137) n10803_0_0t6
private theorem n10803_0_0j7 : SpanFeatureComponent (atomOwner ⟨10803,by decide⟩) 137 (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) (⟨18080889,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10803_0_0v (by simp) n10803_0_0t7
private theorem n10803_0_0j8 : SpanFeatureComponent (atomOwner ⟨10803,by decide⟩) 137 (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) (⟨18080889,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10803_0_0v (by simp) n10803_0_0t8
private theorem n10803_0_0j9 : SpanFeatureComponent (atomOwner ⟨10803,by decide⟩) 137 (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) (⟨18080889,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10803_0_0v (by simp) n10803_0_0t9
private theorem n10803_0_0j4 : SpanFeatureComponent (atomOwner ⟨10803,by decide⟩) 137 (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) (⟨18080889,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10803_valid endpointValue10804_valid endpointPass10803_4
private theorem n10803_0_0j10 : SpanFeatureComponent (atomOwner ⟨10803,by decide⟩) 137 (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) (⟨18080889,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10803_valid endpointValue10804_valid endpointPass10803_10
theorem atomReplay10803 : Numerics.SpanFeatureBounds (atomOwner ⟨10803,by decide⟩) (atomSpan ⟨10803,by decide⟩) (atomLeft ⟨10803,by decide⟩) (atomRight ⟨10803,by decide⟩) := by
  have hs : atomSpan ⟨10803,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10803,by decide⟩ = (⟨3905418151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10803,by decide⟩ = (⟨18080889,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10803_0_0j0
  · exact n10803_0_0j1
  · exact n10803_0_0j2
  · exact n10803_0_0j3
  · exact n10803_0_0j4
  · exact n10803_0_0j5
  · exact n10803_0_0j6
  · exact n10803_0_0j7
  · exact n10803_0_0j8
  · exact n10803_0_0j9
  · exact n10803_0_0j10
private theorem n10804_0_0j0 : SpanFeatureComponent (atomOwner ⟨10804,by decide⟩) 137 (⟨18080889,26214400,by decide,by decide⟩ : ℚ) (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10804_0_0v (by simp) n10804_0_0t0
private theorem n10804_0_0j1 : SpanFeatureComponent (atomOwner ⟨10804,by decide⟩) 137 (⟨18080889,26214400,by decide,by decide⟩ : ℚ) (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10804_0_0v (by simp) n10804_0_0t1
private theorem n10804_0_0j2 : SpanFeatureComponent (atomOwner ⟨10804,by decide⟩) 137 (⟨18080889,26214400,by decide,by decide⟩ : ℚ) (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10804_0_0v (by simp) n10804_0_0t2
private theorem n10804_0_0j3 : SpanFeatureComponent (atomOwner ⟨10804,by decide⟩) 137 (⟨18080889,26214400,by decide,by decide⟩ : ℚ) (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10804_0_0v (by simp) n10804_0_0t3
private theorem n10804_0_0j5 : SpanFeatureComponent (atomOwner ⟨10804,by decide⟩) 137 (⟨18080889,26214400,by decide,by decide⟩ : ℚ) (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10804_0_0v (by simp) n10804_0_0t5
private theorem n10804_0_0j6 : SpanFeatureComponent (atomOwner ⟨10804,by decide⟩) 137 (⟨18080889,26214400,by decide,by decide⟩ : ℚ) (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10804_0_0v (fun _ => activeSpan137) n10804_0_0t6
private theorem n10804_0_0j7 : SpanFeatureComponent (atomOwner ⟨10804,by decide⟩) 137 (⟨18080889,26214400,by decide,by decide⟩ : ℚ) (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10804_0_0v (by simp) n10804_0_0t7
private theorem n10804_0_0j8 : SpanFeatureComponent (atomOwner ⟨10804,by decide⟩) 137 (⟨18080889,26214400,by decide,by decide⟩ : ℚ) (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10804_0_0v (by simp) n10804_0_0t8
private theorem n10804_0_0j9 : SpanFeatureComponent (atomOwner ⟨10804,by decide⟩) 137 (⟨18080889,26214400,by decide,by decide⟩ : ℚ) (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10804_0_0v (by simp) n10804_0_0t9
private theorem n10804_0_0j4 : SpanFeatureComponent (atomOwner ⟨10804,by decide⟩) 137 (⟨18080889,26214400,by decide,by decide⟩ : ℚ) (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10804_valid endpointValue10805_valid endpointPass10804_4
private theorem n10804_0_0j10 : SpanFeatureComponent (atomOwner ⟨10804,by decide⟩) 137 (⟨18080889,26214400,by decide,by decide⟩ : ℚ) (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10804_valid endpointValue10805_valid endpointPass10804_10
theorem atomReplay10804 : Numerics.SpanFeatureBounds (atomOwner ⟨10804,by decide⟩) (atomSpan ⟨10804,by decide⟩) (atomLeft ⟨10804,by decide⟩) (atomRight ⟨10804,by decide⟩) := by
  have hs : atomSpan ⟨10804,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10804,by decide⟩ = (⟨18080889,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10804,by decide⟩ = (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10804_0_0j0
  · exact n10804_0_0j1
  · exact n10804_0_0j2
  · exact n10804_0_0j3
  · exact n10804_0_0j4
  · exact n10804_0_0j5
  · exact n10804_0_0j6
  · exact n10804_0_0j7
  · exact n10804_0_0j8
  · exact n10804_0_0j9
  · exact n10804_0_0j10
private theorem n10805_0_0j0 : SpanFeatureComponent (atomOwner ⟨10805,by decide⟩) 137 (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) (⟨12204929,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10805_0_0v (by simp) n10805_0_0t0
private theorem n10805_0_0j1 : SpanFeatureComponent (atomOwner ⟨10805,by decide⟩) 137 (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) (⟨12204929,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10805_0_0v (by simp) n10805_0_0t1
private theorem n10805_0_0j2 : SpanFeatureComponent (atomOwner ⟨10805,by decide⟩) 137 (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) (⟨12204929,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10805_0_0v (by simp) n10805_0_0t2
private theorem n10805_0_0j3 : SpanFeatureComponent (atomOwner ⟨10805,by decide⟩) 137 (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) (⟨12204929,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10805_0_0v (by simp) n10805_0_0t3
private theorem n10805_0_0j5 : SpanFeatureComponent (atomOwner ⟨10805,by decide⟩) 137 (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) (⟨12204929,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10805_0_0v (by simp) n10805_0_0t5
private theorem n10805_0_0j6 : SpanFeatureComponent (atomOwner ⟨10805,by decide⟩) 137 (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) (⟨12204929,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10805_0_0v (fun _ => activeSpan137) n10805_0_0t6
private theorem n10805_0_0j7 : SpanFeatureComponent (atomOwner ⟨10805,by decide⟩) 137 (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) (⟨12204929,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10805_0_0v (by simp) n10805_0_0t7
private theorem n10805_0_0j8 : SpanFeatureComponent (atomOwner ⟨10805,by decide⟩) 137 (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) (⟨12204929,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10805_0_0v (by simp) n10805_0_0t8
private theorem n10805_0_0j9 : SpanFeatureComponent (atomOwner ⟨10805,by decide⟩) 137 (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) (⟨12204929,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10805_0_0v (by simp) n10805_0_0t9
private theorem n10805_0_0j4 : SpanFeatureComponent (atomOwner ⟨10805,by decide⟩) 137 (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) (⟨12204929,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10805_valid endpointValue10806_valid endpointPass10805_4
private theorem n10805_0_0j10 : SpanFeatureComponent (atomOwner ⟨10805,by decide⟩) 137 (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) (⟨12204929,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10805_valid endpointValue10806_valid endpointPass10805_10
theorem atomReplay10805 : Numerics.SpanFeatureBounds (atomOwner ⟨10805,by decide⟩) (atomSpan ⟨10805,by decide⟩) (atomLeft ⟨10805,by decide⟩) (atomRight ⟨10805,by decide⟩) := by
  have hs : atomSpan ⟨10805,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10805,by decide⟩ = (⟨3905525069,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10805,by decide⟩ = (⟨12204929,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10805_0_0j0
  · exact n10805_0_0j1
  · exact n10805_0_0j2
  · exact n10805_0_0j3
  · exact n10805_0_0j4
  · exact n10805_0_0j5
  · exact n10805_0_0j6
  · exact n10805_0_0j7
  · exact n10805_0_0j8
  · exact n10805_0_0j9
  · exact n10805_0_0j10
private theorem n10806_0_0j0 : SpanFeatureComponent (atomOwner ⟨10806,by decide⟩) 137 (⟨12204929,17694720,by decide,by decide⟩ : ℚ) (⟨144652913,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10806_0_0v (by simp) n10806_0_0t0
private theorem n10806_0_0j1 : SpanFeatureComponent (atomOwner ⟨10806,by decide⟩) 137 (⟨12204929,17694720,by decide,by decide⟩ : ℚ) (⟨144652913,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10806_0_0v (by simp) n10806_0_0t1
private theorem n10806_0_0j2 : SpanFeatureComponent (atomOwner ⟨10806,by decide⟩) 137 (⟨12204929,17694720,by decide,by decide⟩ : ℚ) (⟨144652913,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10806_0_0v (by simp) n10806_0_0t2
private theorem n10806_0_0j3 : SpanFeatureComponent (atomOwner ⟨10806,by decide⟩) 137 (⟨12204929,17694720,by decide,by decide⟩ : ℚ) (⟨144652913,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10806_0_0v (by simp) n10806_0_0t3
private theorem n10806_0_0j5 : SpanFeatureComponent (atomOwner ⟨10806,by decide⟩) 137 (⟨12204929,17694720,by decide,by decide⟩ : ℚ) (⟨144652913,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10806_0_0v (by simp) n10806_0_0t5
private theorem n10806_0_0j6 : SpanFeatureComponent (atomOwner ⟨10806,by decide⟩) 137 (⟨12204929,17694720,by decide,by decide⟩ : ℚ) (⟨144652913,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10806_0_0v (fun _ => activeSpan137) n10806_0_0t6
private theorem n10806_0_0j7 : SpanFeatureComponent (atomOwner ⟨10806,by decide⟩) 137 (⟨12204929,17694720,by decide,by decide⟩ : ℚ) (⟨144652913,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10806_0_0v (by simp) n10806_0_0t7
private theorem n10806_0_0j8 : SpanFeatureComponent (atomOwner ⟨10806,by decide⟩) 137 (⟨12204929,17694720,by decide,by decide⟩ : ℚ) (⟨144652913,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10806_0_0v (by simp) n10806_0_0t8
private theorem n10806_0_0j9 : SpanFeatureComponent (atomOwner ⟨10806,by decide⟩) 137 (⟨12204929,17694720,by decide,by decide⟩ : ℚ) (⟨144652913,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10806_0_0v (by simp) n10806_0_0t9
private theorem n10806_0_0j4 : SpanFeatureComponent (atomOwner ⟨10806,by decide⟩) 137 (⟨12204929,17694720,by decide,by decide⟩ : ℚ) (⟨144652913,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10806_valid endpointValue10807_valid endpointPass10806_4
private theorem n10806_0_0j10 : SpanFeatureComponent (atomOwner ⟨10806,by decide⟩) 137 (⟨12204929,17694720,by decide,by decide⟩ : ℚ) (⟨144652913,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10806_valid endpointValue10807_valid endpointPass10806_10
theorem atomReplay10806 : Numerics.SpanFeatureBounds (atomOwner ⟨10806,by decide⟩) (atomSpan ⟨10806,by decide⟩) (atomLeft ⟨10806,by decide⟩) (atomRight ⟨10806,by decide⟩) := by
  have hs : atomSpan ⟨10806,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10806,by decide⟩ = (⟨12204929,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10806,by decide⟩ = (⟨144652913,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10806_0_0j0
  · exact n10806_0_0j1
  · exact n10806_0_0j2
  · exact n10806_0_0j3
  · exact n10806_0_0j4
  · exact n10806_0_0j5
  · exact n10806_0_0j6
  · exact n10806_0_0j7
  · exact n10806_0_0j8
  · exact n10806_0_0j9
  · exact n10806_0_0j10
private theorem n10807_0_0j0 : SpanFeatureComponent (atomOwner ⟨10807,by decide⟩) 137 (⟨144652913,209715200,by decide,by decide⟩ : ℚ) (⟨488209897,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10807_0_0v (by simp) n10807_0_0t0
private theorem n10807_0_0j1 : SpanFeatureComponent (atomOwner ⟨10807,by decide⟩) 137 (⟨144652913,209715200,by decide,by decide⟩ : ℚ) (⟨488209897,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10807_0_0v (by simp) n10807_0_0t1
private theorem n10807_0_0j2 : SpanFeatureComponent (atomOwner ⟨10807,by decide⟩) 137 (⟨144652913,209715200,by decide,by decide⟩ : ℚ) (⟨488209897,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10807_0_0v (by simp) n10807_0_0t2
private theorem n10807_0_0j3 : SpanFeatureComponent (atomOwner ⟨10807,by decide⟩) 137 (⟨144652913,209715200,by decide,by decide⟩ : ℚ) (⟨488209897,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10807_0_0v (by simp) n10807_0_0t3
private theorem n10807_0_0j5 : SpanFeatureComponent (atomOwner ⟨10807,by decide⟩) 137 (⟨144652913,209715200,by decide,by decide⟩ : ℚ) (⟨488209897,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10807_0_0v (by simp) n10807_0_0t5
private theorem n10807_0_0j6 : SpanFeatureComponent (atomOwner ⟨10807,by decide⟩) 137 (⟨144652913,209715200,by decide,by decide⟩ : ℚ) (⟨488209897,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10807_0_0v (fun _ => activeSpan137) n10807_0_0t6
private theorem n10807_0_0j7 : SpanFeatureComponent (atomOwner ⟨10807,by decide⟩) 137 (⟨144652913,209715200,by decide,by decide⟩ : ℚ) (⟨488209897,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10807_0_0v (by simp) n10807_0_0t7
private theorem n10807_0_0j8 : SpanFeatureComponent (atomOwner ⟨10807,by decide⟩) 137 (⟨144652913,209715200,by decide,by decide⟩ : ℚ) (⟨488209897,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10807_0_0v (by simp) n10807_0_0t8
private theorem n10807_0_0j9 : SpanFeatureComponent (atomOwner ⟨10807,by decide⟩) 137 (⟨144652913,209715200,by decide,by decide⟩ : ℚ) (⟨488209897,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10807_0_0v (by simp) n10807_0_0t9
private theorem n10807_0_0j4 : SpanFeatureComponent (atomOwner ⟨10807,by decide⟩) 137 (⟨144652913,209715200,by decide,by decide⟩ : ℚ) (⟨488209897,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10807_valid endpointValue10808_valid endpointPass10807_4
private theorem n10807_0_0j10 : SpanFeatureComponent (atomOwner ⟨10807,by decide⟩) 137 (⟨144652913,209715200,by decide,by decide⟩ : ℚ) (⟨488209897,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10807_valid endpointValue10808_valid endpointPass10807_10
theorem atomReplay10807 : Numerics.SpanFeatureBounds (atomOwner ⟨10807,by decide⟩) (atomSpan ⟨10807,by decide⟩) (atomLeft ⟨10807,by decide⟩) (atomRight ⟨10807,by decide⟩) := by
  have hs : atomSpan ⟨10807,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10807,by decide⟩ = (⟨144652913,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10807,by decide⟩ = (⟨488209897,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10807_0_0j0
  · exact n10807_0_0j1
  · exact n10807_0_0j2
  · exact n10807_0_0j3
  · exact n10807_0_0j4
  · exact n10807_0_0j5
  · exact n10807_0_0j6
  · exact n10807_0_0j7
  · exact n10807_0_0j8
  · exact n10807_0_0j9
  · exact n10807_0_0j10
private theorem n10808_0_0j0 : SpanFeatureComponent (atomOwner ⟨10808,by decide⟩) 137 (⟨488209897,707788800,by decide,by decide⟩ : ℚ) (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10808_0_0v (by simp) n10808_0_0t0
private theorem n10808_0_0j1 : SpanFeatureComponent (atomOwner ⟨10808,by decide⟩) 137 (⟨488209897,707788800,by decide,by decide⟩ : ℚ) (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10808_0_0v (by simp) n10808_0_0t1
private theorem n10808_0_0j2 : SpanFeatureComponent (atomOwner ⟨10808,by decide⟩) 137 (⟨488209897,707788800,by decide,by decide⟩ : ℚ) (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10808_0_0v (by simp) n10808_0_0t2
private theorem n10808_0_0j3 : SpanFeatureComponent (atomOwner ⟨10808,by decide⟩) 137 (⟨488209897,707788800,by decide,by decide⟩ : ℚ) (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10808_0_0v (by simp) n10808_0_0t3
private theorem n10808_0_0j5 : SpanFeatureComponent (atomOwner ⟨10808,by decide⟩) 137 (⟨488209897,707788800,by decide,by decide⟩ : ℚ) (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10808_0_0v (by simp) n10808_0_0t5
private theorem n10808_0_0j6 : SpanFeatureComponent (atomOwner ⟨10808,by decide⟩) 137 (⟨488209897,707788800,by decide,by decide⟩ : ℚ) (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10808_0_0v (fun _ => activeSpan137) n10808_0_0t6
private theorem n10808_0_0j7 : SpanFeatureComponent (atomOwner ⟨10808,by decide⟩) 137 (⟨488209897,707788800,by decide,by decide⟩ : ℚ) (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10808_0_0v (by simp) n10808_0_0t7
private theorem n10808_0_0j8 : SpanFeatureComponent (atomOwner ⟨10808,by decide⟩) 137 (⟨488209897,707788800,by decide,by decide⟩ : ℚ) (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10808_0_0v (by simp) n10808_0_0t8
private theorem n10808_0_0j9 : SpanFeatureComponent (atomOwner ⟨10808,by decide⟩) 137 (⟨488209897,707788800,by decide,by decide⟩ : ℚ) (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10808_0_0v (by simp) n10808_0_0t9
private theorem n10808_0_0j4 : SpanFeatureComponent (atomOwner ⟨10808,by decide⟩) 137 (⟨488209897,707788800,by decide,by decide⟩ : ℚ) (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10808_valid endpointValue10809_valid endpointPass10808_4
private theorem n10808_0_0j10 : SpanFeatureComponent (atomOwner ⟨10808,by decide⟩) 137 (⟨488209897,707788800,by decide,by decide⟩ : ℚ) (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10808_valid endpointValue10809_valid endpointPass10808_10
theorem atomReplay10808 : Numerics.SpanFeatureBounds (atomOwner ⟨10808,by decide⟩) (atomSpan ⟨10808,by decide⟩) (atomLeft ⟨10808,by decide⟩) (atomRight ⟨10808,by decide⟩) := by
  have hs : atomSpan ⟨10808,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10808,by decide⟩ = (⟨488209897,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10808,by decide⟩ = (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10808_0_0j0
  · exact n10808_0_0j1
  · exact n10808_0_0j2
  · exact n10808_0_0j3
  · exact n10808_0_0j4
  · exact n10808_0_0j5
  · exact n10808_0_0j6
  · exact n10808_0_0j7
  · exact n10808_0_0j8
  · exact n10808_0_0j9
  · exact n10808_0_0j10
private theorem n10809_0_0j0 : SpanFeatureComponent (atomOwner ⟨10809,by decide⟩) 137 (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) (⟨35317,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10809_0_0v (by simp) n10809_0_0t0
private theorem n10809_0_0j1 : SpanFeatureComponent (atomOwner ⟨10809,by decide⟩) 137 (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) (⟨35317,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10809_0_0v (by simp) n10809_0_0t1
private theorem n10809_0_0j2 : SpanFeatureComponent (atomOwner ⟨10809,by decide⟩) 137 (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) (⟨35317,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10809_0_0v (by simp) n10809_0_0t2
private theorem n10809_0_0j3 : SpanFeatureComponent (atomOwner ⟨10809,by decide⟩) 137 (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) (⟨35317,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10809_0_0v (by simp) n10809_0_0t3
private theorem n10809_0_0j5 : SpanFeatureComponent (atomOwner ⟨10809,by decide⟩) 137 (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) (⟨35317,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10809_0_0v (by simp) n10809_0_0t5
private theorem n10809_0_0j6 : SpanFeatureComponent (atomOwner ⟨10809,by decide⟩) 137 (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) (⟨35317,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10809_0_0v (fun _ => activeSpan137) n10809_0_0t6
private theorem n10809_0_0j7 : SpanFeatureComponent (atomOwner ⟨10809,by decide⟩) 137 (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) (⟨35317,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10809_0_0v (by simp) n10809_0_0t7
private theorem n10809_0_0j8 : SpanFeatureComponent (atomOwner ⟨10809,by decide⟩) 137 (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) (⟨35317,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10809_0_0v (by simp) n10809_0_0t8
private theorem n10809_0_0j9 : SpanFeatureComponent (atomOwner ⟨10809,by decide⟩) 137 (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) (⟨35317,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10809_0_0v (by simp) n10809_0_0t9
private theorem n10809_0_0j4 : SpanFeatureComponent (atomOwner ⟨10809,by decide⟩) 137 (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) (⟨35317,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10809_valid endpointValue10810_valid endpointPass10809_4
private theorem n10809_0_0j10 : SpanFeatureComponent (atomOwner ⟨10809,by decide⟩) 137 (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) (⟨35317,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10809_valid endpointValue10810_valid endpointPass10809_10
theorem atomReplay10809 : Numerics.SpanFeatureBounds (atomOwner ⟨10809,by decide⟩) (atomSpan ⟨10809,by decide⟩) (atomLeft ⟨10809,by decide⟩) (atomRight ⟨10809,by decide⟩) := by
  have hs : atomSpan ⟨10809,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10809,by decide⟩ = (⟨3905728849,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10809,by decide⟩ = (⟨35317,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10809_0_0j0
  · exact n10809_0_0j1
  · exact n10809_0_0j2
  · exact n10809_0_0j3
  · exact n10809_0_0j4
  · exact n10809_0_0j5
  · exact n10809_0_0j6
  · exact n10809_0_0j7
  · exact n10809_0_0j8
  · exact n10809_0_0j9
  · exact n10809_0_0j10
private theorem n10810_0_0j0 : SpanFeatureComponent (atomOwner ⟨10810,by decide⟩) 137 (⟨35317,51200,by decide,by decide⟩ : ℚ) (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10810_0_0v (by simp) n10810_0_0t0
private theorem n10810_0_0j1 : SpanFeatureComponent (atomOwner ⟨10810,by decide⟩) 137 (⟨35317,51200,by decide,by decide⟩ : ℚ) (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10810_0_0v (by simp) n10810_0_0t1
private theorem n10810_0_0j2 : SpanFeatureComponent (atomOwner ⟨10810,by decide⟩) 137 (⟨35317,51200,by decide,by decide⟩ : ℚ) (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10810_0_0v (by simp) n10810_0_0t2
private theorem n10810_0_0j3 : SpanFeatureComponent (atomOwner ⟨10810,by decide⟩) 137 (⟨35317,51200,by decide,by decide⟩ : ℚ) (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10810_0_0v (by simp) n10810_0_0t3
private theorem n10810_0_0j5 : SpanFeatureComponent (atomOwner ⟨10810,by decide⟩) 137 (⟨35317,51200,by decide,by decide⟩ : ℚ) (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10810_0_0v (by simp) n10810_0_0t5
private theorem n10810_0_0j6 : SpanFeatureComponent (atomOwner ⟨10810,by decide⟩) 137 (⟨35317,51200,by decide,by decide⟩ : ℚ) (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10810_0_0v (fun _ => activeSpan137) n10810_0_0t6
private theorem n10810_0_0j7 : SpanFeatureComponent (atomOwner ⟨10810,by decide⟩) 137 (⟨35317,51200,by decide,by decide⟩ : ℚ) (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10810_0_0v (by simp) n10810_0_0t7
private theorem n10810_0_0j8 : SpanFeatureComponent (atomOwner ⟨10810,by decide⟩) 137 (⟨35317,51200,by decide,by decide⟩ : ℚ) (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10810_0_0v (by simp) n10810_0_0t8
private theorem n10810_0_0j9 : SpanFeatureComponent (atomOwner ⟨10810,by decide⟩) 137 (⟨35317,51200,by decide,by decide⟩ : ℚ) (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10810_0_0v (by simp) n10810_0_0t9
private theorem n10810_0_0j4 : SpanFeatureComponent (atomOwner ⟨10810,by decide⟩) 137 (⟨35317,51200,by decide,by decide⟩ : ℚ) (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10810_valid endpointValue10811_valid endpointPass10810_4
private theorem n10810_0_0j10 : SpanFeatureComponent (atomOwner ⟨10810,by decide⟩) 137 (⟨35317,51200,by decide,by decide⟩ : ℚ) (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10810_valid endpointValue10811_valid endpointPass10810_10
theorem atomReplay10810 : Numerics.SpanFeatureBounds (atomOwner ⟨10810,by decide⟩) (atomSpan ⟨10810,by decide⟩) (atomLeft ⟨10810,by decide⟩) (atomRight ⟨10810,by decide⟩) := by
  have hs : atomSpan ⟨10810,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10810,by decide⟩ = (⟨35317,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10810,by decide⟩ = (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10810_0_0j0
  · exact n10810_0_0j1
  · exact n10810_0_0j2
  · exact n10810_0_0j3
  · exact n10810_0_0j4
  · exact n10810_0_0j5
  · exact n10810_0_0j6
  · exact n10810_0_0j7
  · exact n10810_0_0j8
  · exact n10810_0_0j9
  · exact n10810_0_0j10
private theorem n10811_0_0j0 : SpanFeatureComponent (atomOwner ⟨10811,by decide⟩) 137 (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) (⟨488234087,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10811_0_0v (by simp) n10811_0_0t0
private theorem n10811_0_0j1 : SpanFeatureComponent (atomOwner ⟨10811,by decide⟩) 137 (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) (⟨488234087,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10811_0_0v (by simp) n10811_0_0t1
private theorem n10811_0_0j2 : SpanFeatureComponent (atomOwner ⟨10811,by decide⟩) 137 (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) (⟨488234087,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10811_0_0v (by simp) n10811_0_0t2
private theorem n10811_0_0j3 : SpanFeatureComponent (atomOwner ⟨10811,by decide⟩) 137 (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) (⟨488234087,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10811_0_0v (by simp) n10811_0_0t3
private theorem n10811_0_0j5 : SpanFeatureComponent (atomOwner ⟨10811,by decide⟩) 137 (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) (⟨488234087,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10811_0_0v (by simp) n10811_0_0t5
private theorem n10811_0_0j6 : SpanFeatureComponent (atomOwner ⟨10811,by decide⟩) 137 (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) (⟨488234087,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10811_0_0v (fun _ => activeSpan137) n10811_0_0t6
private theorem n10811_0_0j7 : SpanFeatureComponent (atomOwner ⟨10811,by decide⟩) 137 (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) (⟨488234087,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10811_0_0v (by simp) n10811_0_0t7
private theorem n10811_0_0j8 : SpanFeatureComponent (atomOwner ⟨10811,by decide⟩) 137 (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) (⟨488234087,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10811_0_0v (by simp) n10811_0_0t8
private theorem n10811_0_0j9 : SpanFeatureComponent (atomOwner ⟨10811,by decide⟩) 137 (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) (⟨488234087,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10811_0_0v (by simp) n10811_0_0t9
private theorem n10811_0_0j4 : SpanFeatureComponent (atomOwner ⟨10811,by decide⟩) 137 (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) (⟨488234087,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10811_valid endpointValue10812_valid endpointPass10811_4
private theorem n10811_0_0j10 : SpanFeatureComponent (atomOwner ⟨10811,by decide⟩) 137 (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) (⟨488234087,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10811_valid endpointValue10812_valid endpointPass10811_10
theorem atomReplay10811 : Numerics.SpanFeatureBounds (atomOwner ⟨10811,by decide⟩) (atomSpan ⟨10811,by decide⟩) (atomLeft ⟨10811,by decide⟩) (atomRight ⟨10811,by decide⟩) := by
  have hs : atomSpan ⟨10811,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10811,by decide⟩ = (⟨781165123,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10811,by decide⟩ = (⟨488234087,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10811_0_0j0
  · exact n10811_0_0j1
  · exact n10811_0_0j2
  · exact n10811_0_0j3
  · exact n10811_0_0j4
  · exact n10811_0_0j5
  · exact n10811_0_0j6
  · exact n10811_0_0j7
  · exact n10811_0_0j8
  · exact n10811_0_0j9
  · exact n10811_0_0j10
private theorem n10812_0_0j0 : SpanFeatureComponent (atomOwner ⟨10812,by decide⟩) 137 (⟨488234087,707788800,by decide,by decide⟩ : ℚ) (⟨144663663,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10812_0_0v (by simp) n10812_0_0t0
private theorem n10812_0_0j1 : SpanFeatureComponent (atomOwner ⟨10812,by decide⟩) 137 (⟨488234087,707788800,by decide,by decide⟩ : ℚ) (⟨144663663,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10812_0_0v (by simp) n10812_0_0t1
private theorem n10812_0_0j2 : SpanFeatureComponent (atomOwner ⟨10812,by decide⟩) 137 (⟨488234087,707788800,by decide,by decide⟩ : ℚ) (⟨144663663,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10812_0_0v (by simp) n10812_0_0t2
private theorem n10812_0_0j3 : SpanFeatureComponent (atomOwner ⟨10812,by decide⟩) 137 (⟨488234087,707788800,by decide,by decide⟩ : ℚ) (⟨144663663,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10812_0_0v (by simp) n10812_0_0t3
private theorem n10812_0_0j5 : SpanFeatureComponent (atomOwner ⟨10812,by decide⟩) 137 (⟨488234087,707788800,by decide,by decide⟩ : ℚ) (⟨144663663,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10812_0_0v (by simp) n10812_0_0t5
private theorem n10812_0_0j6 : SpanFeatureComponent (atomOwner ⟨10812,by decide⟩) 137 (⟨488234087,707788800,by decide,by decide⟩ : ℚ) (⟨144663663,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10812_0_0v (fun _ => activeSpan137) n10812_0_0t6
private theorem n10812_0_0j7 : SpanFeatureComponent (atomOwner ⟨10812,by decide⟩) 137 (⟨488234087,707788800,by decide,by decide⟩ : ℚ) (⟨144663663,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10812_0_0v (by simp) n10812_0_0t7
private theorem n10812_0_0j8 : SpanFeatureComponent (atomOwner ⟨10812,by decide⟩) 137 (⟨488234087,707788800,by decide,by decide⟩ : ℚ) (⟨144663663,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10812_0_0v (by simp) n10812_0_0t8
private theorem n10812_0_0j9 : SpanFeatureComponent (atomOwner ⟨10812,by decide⟩) 137 (⟨488234087,707788800,by decide,by decide⟩ : ℚ) (⟨144663663,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10812_0_0v (by simp) n10812_0_0t9
private theorem n10812_0_0j4 : SpanFeatureComponent (atomOwner ⟨10812,by decide⟩) 137 (⟨488234087,707788800,by decide,by decide⟩ : ℚ) (⟨144663663,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10812_valid endpointValue10813_valid endpointPass10812_4
private theorem n10812_0_0j10 : SpanFeatureComponent (atomOwner ⟨10812,by decide⟩) 137 (⟨488234087,707788800,by decide,by decide⟩ : ℚ) (⟨144663663,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10812_valid endpointValue10813_valid endpointPass10812_10
theorem atomReplay10812 : Numerics.SpanFeatureBounds (atomOwner ⟨10812,by decide⟩) (atomSpan ⟨10812,by decide⟩) (atomLeft ⟨10812,by decide⟩) (atomRight ⟨10812,by decide⟩) := by
  have hs : atomSpan ⟨10812,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10812,by decide⟩ = (⟨488234087,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10812,by decide⟩ = (⟨144663663,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10812_0_0j0
  · exact n10812_0_0j1
  · exact n10812_0_0j2
  · exact n10812_0_0j3
  · exact n10812_0_0j4
  · exact n10812_0_0j5
  · exact n10812_0_0j6
  · exact n10812_0_0j7
  · exact n10812_0_0j8
  · exact n10812_0_0j9
  · exact n10812_0_0j10
private theorem n10813_0_0j0 : SpanFeatureComponent (atomOwner ⟨10813,by decide⟩) 137 (⟨144663663,209715200,by decide,by decide⟩ : ℚ) (⟨61030691,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10813_0_0v (by simp) n10813_0_0t0
private theorem n10813_0_0j1 : SpanFeatureComponent (atomOwner ⟨10813,by decide⟩) 137 (⟨144663663,209715200,by decide,by decide⟩ : ℚ) (⟨61030691,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10813_0_0v (by simp) n10813_0_0t1
private theorem n10813_0_0j2 : SpanFeatureComponent (atomOwner ⟨10813,by decide⟩) 137 (⟨144663663,209715200,by decide,by decide⟩ : ℚ) (⟨61030691,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10813_0_0v (by simp) n10813_0_0t2
private theorem n10813_0_0j3 : SpanFeatureComponent (atomOwner ⟨10813,by decide⟩) 137 (⟨144663663,209715200,by decide,by decide⟩ : ℚ) (⟨61030691,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10813_0_0v (by simp) n10813_0_0t3
private theorem n10813_0_0j5 : SpanFeatureComponent (atomOwner ⟨10813,by decide⟩) 137 (⟨144663663,209715200,by decide,by decide⟩ : ℚ) (⟨61030691,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10813_0_0v (by simp) n10813_0_0t5
private theorem n10813_0_0j6 : SpanFeatureComponent (atomOwner ⟨10813,by decide⟩) 137 (⟨144663663,209715200,by decide,by decide⟩ : ℚ) (⟨61030691,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10813_0_0v (fun _ => activeSpan137) n10813_0_0t6
private theorem n10813_0_0j7 : SpanFeatureComponent (atomOwner ⟨10813,by decide⟩) 137 (⟨144663663,209715200,by decide,by decide⟩ : ℚ) (⟨61030691,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10813_0_0v (by simp) n10813_0_0t7
private theorem n10813_0_0j8 : SpanFeatureComponent (atomOwner ⟨10813,by decide⟩) 137 (⟨144663663,209715200,by decide,by decide⟩ : ℚ) (⟨61030691,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10813_0_0v (by simp) n10813_0_0t8
private theorem n10813_0_0j9 : SpanFeatureComponent (atomOwner ⟨10813,by decide⟩) 137 (⟨144663663,209715200,by decide,by decide⟩ : ℚ) (⟨61030691,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10813_0_0v (by simp) n10813_0_0t9
private theorem n10813_0_0j4 : SpanFeatureComponent (atomOwner ⟨10813,by decide⟩) 137 (⟨144663663,209715200,by decide,by decide⟩ : ℚ) (⟨61030691,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10813_valid endpointValue10814_valid endpointPass10813_4
private theorem n10813_0_0j10 : SpanFeatureComponent (atomOwner ⟨10813,by decide⟩) 137 (⟨144663663,209715200,by decide,by decide⟩ : ℚ) (⟨61030691,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10813_valid endpointValue10814_valid endpointPass10813_10
theorem atomReplay10813 : Numerics.SpanFeatureBounds (atomOwner ⟨10813,by decide⟩) (atomSpan ⟨10813,by decide⟩) (atomLeft ⟨10813,by decide⟩) (atomRight ⟨10813,by decide⟩) := by
  have hs : atomSpan ⟨10813,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10813,by decide⟩ = (⟨144663663,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10813,by decide⟩ = (⟨61030691,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10813_0_0j0
  · exact n10813_0_0j1
  · exact n10813_0_0j2
  · exact n10813_0_0j3
  · exact n10813_0_0j4
  · exact n10813_0_0j5
  · exact n10813_0_0j6
  · exact n10813_0_0j7
  · exact n10813_0_0j8
  · exact n10813_0_0j9
  · exact n10813_0_0j10
private theorem n10814_0_0j0 : SpanFeatureComponent (atomOwner ⟨10814,by decide⟩) 137 (⟨61030691,88473600,by decide,by decide⟩ : ℚ) (⟨723343,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10814_0_0v (by simp) n10814_0_0t0
private theorem n10814_0_0j1 : SpanFeatureComponent (atomOwner ⟨10814,by decide⟩) 137 (⟨61030691,88473600,by decide,by decide⟩ : ℚ) (⟨723343,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10814_0_0v (by simp) n10814_0_0t1
private theorem n10814_0_0j2 : SpanFeatureComponent (atomOwner ⟨10814,by decide⟩) 137 (⟨61030691,88473600,by decide,by decide⟩ : ℚ) (⟨723343,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10814_0_0v (by simp) n10814_0_0t2
private theorem n10814_0_0j3 : SpanFeatureComponent (atomOwner ⟨10814,by decide⟩) 137 (⟨61030691,88473600,by decide,by decide⟩ : ℚ) (⟨723343,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10814_0_0v (by simp) n10814_0_0t3
private theorem n10814_0_0j5 : SpanFeatureComponent (atomOwner ⟨10814,by decide⟩) 137 (⟨61030691,88473600,by decide,by decide⟩ : ℚ) (⟨723343,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10814_0_0v (by simp) n10814_0_0t5
private theorem n10814_0_0j6 : SpanFeatureComponent (atomOwner ⟨10814,by decide⟩) 137 (⟨61030691,88473600,by decide,by decide⟩ : ℚ) (⟨723343,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10814_0_0v (fun _ => activeSpan137) n10814_0_0t6
private theorem n10814_0_0j7 : SpanFeatureComponent (atomOwner ⟨10814,by decide⟩) 137 (⟨61030691,88473600,by decide,by decide⟩ : ℚ) (⟨723343,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10814_0_0v (by simp) n10814_0_0t7
private theorem n10814_0_0j8 : SpanFeatureComponent (atomOwner ⟨10814,by decide⟩) 137 (⟨61030691,88473600,by decide,by decide⟩ : ℚ) (⟨723343,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10814_0_0v (by simp) n10814_0_0t8
private theorem n10814_0_0j9 : SpanFeatureComponent (atomOwner ⟨10814,by decide⟩) 137 (⟨61030691,88473600,by decide,by decide⟩ : ℚ) (⟨723343,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10814_0_0v (by simp) n10814_0_0t9
private theorem n10814_0_0j4 : SpanFeatureComponent (atomOwner ⟨10814,by decide⟩) 137 (⟨61030691,88473600,by decide,by decide⟩ : ℚ) (⟨723343,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10814_valid endpointValue10815_valid endpointPass10814_4
private theorem n10814_0_0j10 : SpanFeatureComponent (atomOwner ⟨10814,by decide⟩) 137 (⟨61030691,88473600,by decide,by decide⟩ : ℚ) (⟨723343,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10814_valid endpointValue10815_valid endpointPass10814_10
theorem atomReplay10814 : Numerics.SpanFeatureBounds (atomOwner ⟨10814,by decide⟩) (atomSpan ⟨10814,by decide⟩) (atomLeft ⟨10814,by decide⟩) (atomRight ⟨10814,by decide⟩) := by
  have hs : atomSpan ⟨10814,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10814,by decide⟩ = (⟨61030691,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10814,by decide⟩ = (⟨723343,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10814_0_0j0
  · exact n10814_0_0j1
  · exact n10814_0_0j2
  · exact n10814_0_0j3
  · exact n10814_0_0j4
  · exact n10814_0_0j5
  · exact n10814_0_0j6
  · exact n10814_0_0j7
  · exact n10814_0_0j8
  · exact n10814_0_0j9
  · exact n10814_0_0j10
private theorem n10815_0_0j0 : SpanFeatureComponent (atomOwner ⟨10815,by decide⟩) 137 (⟨723343,1048576,by decide,by decide⟩ : ℚ) (⟨7629173,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10815_0_0v (by simp) n10815_0_0t0
private theorem n10815_0_0j1 : SpanFeatureComponent (atomOwner ⟨10815,by decide⟩) 137 (⟨723343,1048576,by decide,by decide⟩ : ℚ) (⟨7629173,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10815_0_0v (by simp) n10815_0_0t1
private theorem n10815_0_0j2 : SpanFeatureComponent (atomOwner ⟨10815,by decide⟩) 137 (⟨723343,1048576,by decide,by decide⟩ : ℚ) (⟨7629173,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10815_0_0v (by simp) n10815_0_0t2
private theorem n10815_0_0j3 : SpanFeatureComponent (atomOwner ⟨10815,by decide⟩) 137 (⟨723343,1048576,by decide,by decide⟩ : ℚ) (⟨7629173,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10815_0_0v (by simp) n10815_0_0t3
private theorem n10815_0_0j5 : SpanFeatureComponent (atomOwner ⟨10815,by decide⟩) 137 (⟨723343,1048576,by decide,by decide⟩ : ℚ) (⟨7629173,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10815_0_0v (by simp) n10815_0_0t5
private theorem n10815_0_0j6 : SpanFeatureComponent (atomOwner ⟨10815,by decide⟩) 137 (⟨723343,1048576,by decide,by decide⟩ : ℚ) (⟨7629173,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10815_0_0v (fun _ => activeSpan137) n10815_0_0t6
private theorem n10815_0_0j7 : SpanFeatureComponent (atomOwner ⟨10815,by decide⟩) 137 (⟨723343,1048576,by decide,by decide⟩ : ℚ) (⟨7629173,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10815_0_0v (by simp) n10815_0_0t7
private theorem n10815_0_0j8 : SpanFeatureComponent (atomOwner ⟨10815,by decide⟩) 137 (⟨723343,1048576,by decide,by decide⟩ : ℚ) (⟨7629173,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10815_0_0v (by simp) n10815_0_0t8
private theorem n10815_0_0j9 : SpanFeatureComponent (atomOwner ⟨10815,by decide⟩) 137 (⟨723343,1048576,by decide,by decide⟩ : ℚ) (⟨7629173,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10815_0_0v (by simp) n10815_0_0t9
private theorem n10815_0_0j4 : SpanFeatureComponent (atomOwner ⟨10815,by decide⟩) 137 (⟨723343,1048576,by decide,by decide⟩ : ℚ) (⟨7629173,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10815_valid endpointValue10816_valid endpointPass10815_4
private theorem n10815_0_0j10 : SpanFeatureComponent (atomOwner ⟨10815,by decide⟩) 137 (⟨723343,1048576,by decide,by decide⟩ : ℚ) (⟨7629173,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10815_valid endpointValue10816_valid endpointPass10815_10
theorem atomReplay10815 : Numerics.SpanFeatureBounds (atomOwner ⟨10815,by decide⟩) (atomSpan ⟨10815,by decide⟩) (atomLeft ⟨10815,by decide⟩) (atomRight ⟨10815,by decide⟩) := by
  have hs : atomSpan ⟨10815,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10815,by decide⟩ = (⟨723343,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10815,by decide⟩ = (⟨7629173,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10815_0_0j0
  · exact n10815_0_0j1
  · exact n10815_0_0j2
  · exact n10815_0_0j3
  · exact n10815_0_0j4
  · exact n10815_0_0j5
  · exact n10815_0_0j6
  · exact n10815_0_0j7
  · exact n10815_0_0j8
  · exact n10815_0_0j9
  · exact n10815_0_0j10

theorem replayPart337 : CoversIndices AtomReplayed 10784 10816 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10784 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10784
  · intro h
    exact atomReplay10785
  · intro h
    exact atomReplay10786
  · intro h
    exact atomReplay10787
  · intro h
    exact atomReplay10788
  · intro h
    exact atomReplay10789
  · intro h
    exact atomReplay10790
  · intro h
    exact atomReplay10791
  · intro h
    exact atomReplay10792
  · intro h
    exact atomReplay10793
  · intro h
    exact atomReplay10794
  · intro h
    exact atomReplay10795
  · intro h
    exact atomReplay10796
  · intro h
    exact atomReplay10797
  · intro h
    exact atomReplay10798
  · intro h
    exact atomReplay10799
  · intro h
    exact atomReplay10800
  · intro h
    exact atomReplay10801
  · intro h
    exact atomReplay10802
  · intro h
    exact atomReplay10803
  · intro h
    exact atomReplay10804
  · intro h
    exact atomReplay10805
  · intro h
    exact atomReplay10806
  · intro h
    exact atomReplay10807
  · intro h
    exact atomReplay10808
  · intro h
    exact atomReplay10809
  · intro h
    exact atomReplay10810
  · intro h
    exact atomReplay10811
  · intro h
    exact atomReplay10812
  · intro h
    exact atomReplay10813
  · intro h
    exact atomReplay10814
  · intro h
    exact atomReplay10815
end Frankl.CertificateFeature
