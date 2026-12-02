import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part058
import Frankl.CertificateFeatureReplay.Part056
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1856_0_0j0 : SpanFeatureComponent (atomOwner ⟨1856,by decide⟩) 122 (⟨87051319,141557760,by decide,by decide⟩ : ℚ) (⟨128965783,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1856_0_0v (by simp) n1856_0_0t0
private theorem n1856_0_0j1 : SpanFeatureComponent (atomOwner ⟨1856,by decide⟩) 122 (⟨87051319,141557760,by decide,by decide⟩ : ℚ) (⟨128965783,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1856_0_0v (by simp) n1856_0_0t1
private theorem n1856_0_0j2 : SpanFeatureComponent (atomOwner ⟨1856,by decide⟩) 122 (⟨87051319,141557760,by decide,by decide⟩ : ℚ) (⟨128965783,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1856_0_0v (by simp) n1856_0_0t2
private theorem n1856_0_0j3 : SpanFeatureComponent (atomOwner ⟨1856,by decide⟩) 122 (⟨87051319,141557760,by decide,by decide⟩ : ℚ) (⟨128965783,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1856_0_0v (by simp) n1856_0_0t3
private theorem n1856_0_0j5 : SpanFeatureComponent (atomOwner ⟨1856,by decide⟩) 122 (⟨87051319,141557760,by decide,by decide⟩ : ℚ) (⟨128965783,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1856_0_0v (by simp) n1856_0_0t5
private theorem n1856_0_0j6 : SpanFeatureComponent (atomOwner ⟨1856,by decide⟩) 122 (⟨87051319,141557760,by decide,by decide⟩ : ℚ) (⟨128965783,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1856_0_0v (fun _ => activeSpan122) n1856_0_0t6
private theorem n1856_0_0j7 : SpanFeatureComponent (atomOwner ⟨1856,by decide⟩) 122 (⟨87051319,141557760,by decide,by decide⟩ : ℚ) (⟨128965783,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1856_0_0v (by simp) n1856_0_0t7
private theorem n1856_0_0j8 : SpanFeatureComponent (atomOwner ⟨1856,by decide⟩) 122 (⟨87051319,141557760,by decide,by decide⟩ : ℚ) (⟨128965783,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1856_0_0v (by simp) n1856_0_0t8
private theorem n1856_0_0j9 : SpanFeatureComponent (atomOwner ⟨1856,by decide⟩) 122 (⟨87051319,141557760,by decide,by decide⟩ : ℚ) (⟨128965783,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1856_0_0v (by simp) n1856_0_0t9
private theorem n1856_0_0j4 : SpanFeatureComponent (atomOwner ⟨1856,by decide⟩) 122 (⟨87051319,141557760,by decide,by decide⟩ : ℚ) (⟨128965783,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1856_valid endpointValue1857_valid endpointPass1856_4
private theorem n1856_0_0j10 : SpanFeatureComponent (atomOwner ⟨1856,by decide⟩) 122 (⟨87051319,141557760,by decide,by decide⟩ : ℚ) (⟨128965783,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1856_valid endpointValue1857_valid endpointPass1856_10
theorem atomReplay1856 : Numerics.SpanFeatureBounds (atomOwner ⟨1856,by decide⟩) (atomSpan ⟨1856,by decide⟩) (atomLeft ⟨1856,by decide⟩) (atomRight ⟨1856,by decide⟩) := by
  have hs : atomSpan ⟨1856,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1856,by decide⟩ = (⟨87051319,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1856,by decide⟩ = (⟨128965783,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1856_0_0j0
  · exact n1856_0_0j1
  · exact n1856_0_0j2
  · exact n1856_0_0j3
  · exact n1856_0_0j4
  · exact n1856_0_0j5
  · exact n1856_0_0j6
  · exact n1856_0_0j7
  · exact n1856_0_0j8
  · exact n1856_0_0j9
  · exact n1856_0_0j10
private theorem n1857_0_0j0 : SpanFeatureComponent (atomOwner ⟨1857,by decide⟩) 122 (⟨128965783,209715200,by decide,by decide⟩ : ℚ) (⟨54407789,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1857_0_0v (by simp) n1857_0_0t0
private theorem n1857_0_0j1 : SpanFeatureComponent (atomOwner ⟨1857,by decide⟩) 122 (⟨128965783,209715200,by decide,by decide⟩ : ℚ) (⟨54407789,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1857_0_0v (by simp) n1857_0_0t1
private theorem n1857_0_0j2 : SpanFeatureComponent (atomOwner ⟨1857,by decide⟩) 122 (⟨128965783,209715200,by decide,by decide⟩ : ℚ) (⟨54407789,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1857_0_0v (by simp) n1857_0_0t2
private theorem n1857_0_0j3 : SpanFeatureComponent (atomOwner ⟨1857,by decide⟩) 122 (⟨128965783,209715200,by decide,by decide⟩ : ℚ) (⟨54407789,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1857_0_0v (by simp) n1857_0_0t3
private theorem n1857_0_0j5 : SpanFeatureComponent (atomOwner ⟨1857,by decide⟩) 122 (⟨128965783,209715200,by decide,by decide⟩ : ℚ) (⟨54407789,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1857_0_0v (by simp) n1857_0_0t5
private theorem n1857_0_0j6 : SpanFeatureComponent (atomOwner ⟨1857,by decide⟩) 122 (⟨128965783,209715200,by decide,by decide⟩ : ℚ) (⟨54407789,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1857_0_0v (fun _ => activeSpan122) n1857_0_0t6
private theorem n1857_0_0j7 : SpanFeatureComponent (atomOwner ⟨1857,by decide⟩) 122 (⟨128965783,209715200,by decide,by decide⟩ : ℚ) (⟨54407789,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1857_0_0v (by simp) n1857_0_0t7
private theorem n1857_0_0j8 : SpanFeatureComponent (atomOwner ⟨1857,by decide⟩) 122 (⟨128965783,209715200,by decide,by decide⟩ : ℚ) (⟨54407789,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1857_0_0v (by simp) n1857_0_0t8
private theorem n1857_0_0j9 : SpanFeatureComponent (atomOwner ⟨1857,by decide⟩) 122 (⟨128965783,209715200,by decide,by decide⟩ : ℚ) (⟨54407789,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1857_0_0v (by simp) n1857_0_0t9
private theorem n1857_0_0j4 : SpanFeatureComponent (atomOwner ⟨1857,by decide⟩) 122 (⟨128965783,209715200,by decide,by decide⟩ : ℚ) (⟨54407789,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1857_valid endpointValue1858_valid endpointPass1857_4
private theorem n1857_0_0j10 : SpanFeatureComponent (atomOwner ⟨1857,by decide⟩) 122 (⟨128965783,209715200,by decide,by decide⟩ : ℚ) (⟨54407789,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1857_valid endpointValue1858_valid endpointPass1857_10
theorem atomReplay1857 : Numerics.SpanFeatureBounds (atomOwner ⟨1857,by decide⟩) (atomSpan ⟨1857,by decide⟩) (atomLeft ⟨1857,by decide⟩) (atomRight ⟨1857,by decide⟩) := by
  have hs : atomSpan ⟨1857,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1857,by decide⟩ = (⟨128965783,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1857,by decide⟩ = (⟨54407789,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1857_0_0j0
  · exact n1857_0_0j1
  · exact n1857_0_0j2
  · exact n1857_0_0j3
  · exact n1857_0_0j4
  · exact n1857_0_0j5
  · exact n1857_0_0j6
  · exact n1857_0_0j7
  · exact n1857_0_0j8
  · exact n1857_0_0j9
  · exact n1857_0_0j10
private theorem n1858_0_0j0 : SpanFeatureComponent (atomOwner ⟨1858,by decide⟩) 122 (⟨54407789,88473600,by decide,by decide⟩ : ℚ) (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1858_0_0v (by simp) n1858_0_0t0
private theorem n1858_0_0j1 : SpanFeatureComponent (atomOwner ⟨1858,by decide⟩) 122 (⟨54407789,88473600,by decide,by decide⟩ : ℚ) (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1858_0_0v (by simp) n1858_0_0t1
private theorem n1858_0_0j2 : SpanFeatureComponent (atomOwner ⟨1858,by decide⟩) 122 (⟨54407789,88473600,by decide,by decide⟩ : ℚ) (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1858_0_0v (by simp) n1858_0_0t2
private theorem n1858_0_0j3 : SpanFeatureComponent (atomOwner ⟨1858,by decide⟩) 122 (⟨54407789,88473600,by decide,by decide⟩ : ℚ) (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1858_0_0v (by simp) n1858_0_0t3
private theorem n1858_0_0j5 : SpanFeatureComponent (atomOwner ⟨1858,by decide⟩) 122 (⟨54407789,88473600,by decide,by decide⟩ : ℚ) (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1858_0_0v (by simp) n1858_0_0t5
private theorem n1858_0_0j6 : SpanFeatureComponent (atomOwner ⟨1858,by decide⟩) 122 (⟨54407789,88473600,by decide,by decide⟩ : ℚ) (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1858_0_0v (fun _ => activeSpan122) n1858_0_0t6
private theorem n1858_0_0j7 : SpanFeatureComponent (atomOwner ⟨1858,by decide⟩) 122 (⟨54407789,88473600,by decide,by decide⟩ : ℚ) (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1858_0_0v (by simp) n1858_0_0t7
private theorem n1858_0_0j8 : SpanFeatureComponent (atomOwner ⟨1858,by decide⟩) 122 (⟨54407789,88473600,by decide,by decide⟩ : ℚ) (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1858_0_0v (by simp) n1858_0_0t8
private theorem n1858_0_0j9 : SpanFeatureComponent (atomOwner ⟨1858,by decide⟩) 122 (⟨54407789,88473600,by decide,by decide⟩ : ℚ) (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1858_0_0v (by simp) n1858_0_0t9
private theorem n1858_0_0j4 : SpanFeatureComponent (atomOwner ⟨1858,by decide⟩) 122 (⟨54407789,88473600,by decide,by decide⟩ : ℚ) (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1858_valid endpointValue1859_valid endpointPass1858_4
private theorem n1858_0_0j10 : SpanFeatureComponent (atomOwner ⟨1858,by decide⟩) 122 (⟨54407789,88473600,by decide,by decide⟩ : ℚ) (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1858_valid endpointValue1859_valid endpointPass1858_10
theorem atomReplay1858 : Numerics.SpanFeatureBounds (atomOwner ⟨1858,by decide⟩) (atomSpan ⟨1858,by decide⟩) (atomLeft ⟨1858,by decide⟩) (atomRight ⟨1858,by decide⟩) := by
  have hs : atomSpan ⟨1858,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1858,by decide⟩ = (⟨54407789,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1858,by decide⟩ = (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1858_0_0j0
  · exact n1858_0_0j1
  · exact n1858_0_0j2
  · exact n1858_0_0j3
  · exact n1858_0_0j4
  · exact n1858_0_0j5
  · exact n1858_0_0j6
  · exact n1858_0_0j7
  · exact n1858_0_0j8
  · exact n1858_0_0j9
  · exact n1858_0_0j10
private theorem n1859_0_0j0 : SpanFeatureComponent (atomOwner ⟨1859,by decide⟩) 122 (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) (⟨16121019,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1859_0_0v (by simp) n1859_0_0t0
private theorem n1859_0_0j1 : SpanFeatureComponent (atomOwner ⟨1859,by decide⟩) 122 (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) (⟨16121019,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1859_0_0v (by simp) n1859_0_0t1
private theorem n1859_0_0j2 : SpanFeatureComponent (atomOwner ⟨1859,by decide⟩) 122 (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) (⟨16121019,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1859_0_0v (by simp) n1859_0_0t2
private theorem n1859_0_0j3 : SpanFeatureComponent (atomOwner ⟨1859,by decide⟩) 122 (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) (⟨16121019,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1859_0_0v (by simp) n1859_0_0t3
private theorem n1859_0_0j5 : SpanFeatureComponent (atomOwner ⟨1859,by decide⟩) 122 (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) (⟨16121019,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1859_0_0v (by simp) n1859_0_0t5
private theorem n1859_0_0j6 : SpanFeatureComponent (atomOwner ⟨1859,by decide⟩) 122 (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) (⟨16121019,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1859_0_0v (fun _ => activeSpan122) n1859_0_0t6
private theorem n1859_0_0j7 : SpanFeatureComponent (atomOwner ⟨1859,by decide⟩) 122 (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) (⟨16121019,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1859_0_0v (by simp) n1859_0_0t7
private theorem n1859_0_0j8 : SpanFeatureComponent (atomOwner ⟨1859,by decide⟩) 122 (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) (⟨16121019,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1859_0_0v (by simp) n1859_0_0t8
private theorem n1859_0_0j9 : SpanFeatureComponent (atomOwner ⟨1859,by decide⟩) 122 (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) (⟨16121019,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1859_0_0v (by simp) n1859_0_0t9
private theorem n1859_0_0j4 : SpanFeatureComponent (atomOwner ⟨1859,by decide⟩) 122 (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) (⟨16121019,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1859_valid endpointValue1860_valid endpointPass1859_4
private theorem n1859_0_0j10 : SpanFeatureComponent (atomOwner ⟨1859,by decide⟩) 122 (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) (⟨16121019,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1859_valid endpointValue1860_valid endpointPass1859_10
theorem atomReplay1859 : Numerics.SpanFeatureBounds (atomOwner ⟨1859,by decide⟩) (atomSpan ⟨1859,by decide⟩) (atomLeft ⟨1859,by decide⟩) (atomRight ⟨1859,by decide⟩) := by
  have hs : atomSpan ⟨1859,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1859,by decide⟩ = (⟨3482119819,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1859,by decide⟩ = (⟨16121019,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1859_0_0j0
  · exact n1859_0_0j1
  · exact n1859_0_0j2
  · exact n1859_0_0j3
  · exact n1859_0_0j4
  · exact n1859_0_0j5
  · exact n1859_0_0j6
  · exact n1859_0_0j7
  · exact n1859_0_0j8
  · exact n1859_0_0j9
  · exact n1859_0_0j10
private theorem n1860_0_0j0 : SpanFeatureComponent (atomOwner ⟨1860,by decide⟩) 122 (⟨16121019,26214400,by decide,by decide⟩ : ℚ) (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1860_0_0v (by simp) n1860_0_0t0
private theorem n1860_0_0j1 : SpanFeatureComponent (atomOwner ⟨1860,by decide⟩) 122 (⟨16121019,26214400,by decide,by decide⟩ : ℚ) (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1860_0_0v (by simp) n1860_0_0t1
private theorem n1860_0_0j2 : SpanFeatureComponent (atomOwner ⟨1860,by decide⟩) 122 (⟨16121019,26214400,by decide,by decide⟩ : ℚ) (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1860_0_0v (by simp) n1860_0_0t2
private theorem n1860_0_0j3 : SpanFeatureComponent (atomOwner ⟨1860,by decide⟩) 122 (⟨16121019,26214400,by decide,by decide⟩ : ℚ) (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1860_0_0v (by simp) n1860_0_0t3
private theorem n1860_0_0j5 : SpanFeatureComponent (atomOwner ⟨1860,by decide⟩) 122 (⟨16121019,26214400,by decide,by decide⟩ : ℚ) (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1860_0_0v (by simp) n1860_0_0t5
private theorem n1860_0_0j6 : SpanFeatureComponent (atomOwner ⟨1860,by decide⟩) 122 (⟨16121019,26214400,by decide,by decide⟩ : ℚ) (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1860_0_0v (fun _ => activeSpan122) n1860_0_0t6
private theorem n1860_0_0j7 : SpanFeatureComponent (atomOwner ⟨1860,by decide⟩) 122 (⟨16121019,26214400,by decide,by decide⟩ : ℚ) (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1860_0_0v (by simp) n1860_0_0t7
private theorem n1860_0_0j8 : SpanFeatureComponent (atomOwner ⟨1860,by decide⟩) 122 (⟨16121019,26214400,by decide,by decide⟩ : ℚ) (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1860_0_0v (by simp) n1860_0_0t8
private theorem n1860_0_0j9 : SpanFeatureComponent (atomOwner ⟨1860,by decide⟩) 122 (⟨16121019,26214400,by decide,by decide⟩ : ℚ) (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1860_0_0v (by simp) n1860_0_0t9
private theorem n1860_0_0j4 : SpanFeatureComponent (atomOwner ⟨1860,by decide⟩) 122 (⟨16121019,26214400,by decide,by decide⟩ : ℚ) (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1860_valid endpointValue1861_valid endpointPass1860_4
private theorem n1860_0_0j10 : SpanFeatureComponent (atomOwner ⟨1860,by decide⟩) 122 (⟨16121019,26214400,by decide,by decide⟩ : ℚ) (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1860_valid endpointValue1861_valid endpointPass1860_10
theorem atomReplay1860 : Numerics.SpanFeatureBounds (atomOwner ⟨1860,by decide⟩) (atomSpan ⟨1860,by decide⟩) (atomLeft ⟨1860,by decide⟩) (atomRight ⟨1860,by decide⟩) := by
  have hs : atomSpan ⟨1860,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1860,by decide⟩ = (⟨16121019,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1860,by decide⟩ = (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1860_0_0j0
  · exact n1860_0_0j1
  · exact n1860_0_0j2
  · exact n1860_0_0j3
  · exact n1860_0_0j4
  · exact n1860_0_0j5
  · exact n1860_0_0j6
  · exact n1860_0_0j7
  · exact n1860_0_0j8
  · exact n1860_0_0j9
  · exact n1860_0_0j10
private theorem n1861_0_0j0 : SpanFeatureComponent (atomOwner ⟨1861,by decide⟩) 122 (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) (⟨850141,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1861_0_0v (by simp) n1861_0_0t0
private theorem n1861_0_0j1 : SpanFeatureComponent (atomOwner ⟨1861,by decide⟩) 122 (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) (⟨850141,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1861_0_0v (by simp) n1861_0_0t1
private theorem n1861_0_0j2 : SpanFeatureComponent (atomOwner ⟨1861,by decide⟩) 122 (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) (⟨850141,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1861_0_0v (by simp) n1861_0_0t2
private theorem n1861_0_0j3 : SpanFeatureComponent (atomOwner ⟨1861,by decide⟩) 122 (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) (⟨850141,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1861_0_0v (by simp) n1861_0_0t3
private theorem n1861_0_0j5 : SpanFeatureComponent (atomOwner ⟨1861,by decide⟩) 122 (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) (⟨850141,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1861_0_0v (by simp) n1861_0_0t5
private theorem n1861_0_0j6 : SpanFeatureComponent (atomOwner ⟨1861,by decide⟩) 122 (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) (⟨850141,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1861_0_0v (fun _ => activeSpan122) n1861_0_0t6
private theorem n1861_0_0j7 : SpanFeatureComponent (atomOwner ⟨1861,by decide⟩) 122 (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) (⟨850141,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1861_0_0v (by simp) n1861_0_0t7
private theorem n1861_0_0j8 : SpanFeatureComponent (atomOwner ⟨1861,by decide⟩) 122 (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) (⟨850141,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1861_0_0v (by simp) n1861_0_0t8
private theorem n1861_0_0j9 : SpanFeatureComponent (atomOwner ⟨1861,by decide⟩) 122 (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) (⟨850141,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1861_0_0v (by simp) n1861_0_0t9
private theorem n1861_0_0j4 : SpanFeatureComponent (atomOwner ⟨1861,by decide⟩) 122 (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) (⟨850141,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1861_valid endpointValue1862_valid endpointPass1861_4
private theorem n1861_0_0j10 : SpanFeatureComponent (atomOwner ⟨1861,by decide⟩) 122 (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) (⟨850141,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1861_valid endpointValue1862_valid endpointPass1861_10
theorem atomReplay1861 : Numerics.SpanFeatureBounds (atomOwner ⟨1861,by decide⟩) (atomSpan ⟨1861,by decide⟩) (atomLeft ⟨1861,by decide⟩) (atomRight ⟨1861,by decide⟩) := by
  have hs : atomSpan ⟨1861,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1861,by decide⟩ = (⟨696431869,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1861,by decide⟩ = (⟨850141,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1861_0_0j0
  · exact n1861_0_0j1
  · exact n1861_0_0j2
  · exact n1861_0_0j3
  · exact n1861_0_0j4
  · exact n1861_0_0j5
  · exact n1861_0_0j6
  · exact n1861_0_0j7
  · exact n1861_0_0j8
  · exact n1861_0_0j9
  · exact n1861_0_0j10
private theorem n1862_0_0j0 : SpanFeatureComponent (atomOwner ⟨1862,by decide⟩) 122 (⟨850141,1382400,by decide,by decide⟩ : ℚ) (⟨435276343,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1862_0_0v (by simp) n1862_0_0t0
private theorem n1862_0_0j1 : SpanFeatureComponent (atomOwner ⟨1862,by decide⟩) 122 (⟨850141,1382400,by decide,by decide⟩ : ℚ) (⟨435276343,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1862_0_0v (by simp) n1862_0_0t1
private theorem n1862_0_0j2 : SpanFeatureComponent (atomOwner ⟨1862,by decide⟩) 122 (⟨850141,1382400,by decide,by decide⟩ : ℚ) (⟨435276343,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1862_0_0v (by simp) n1862_0_0t2
private theorem n1862_0_0j3 : SpanFeatureComponent (atomOwner ⟨1862,by decide⟩) 122 (⟨850141,1382400,by decide,by decide⟩ : ℚ) (⟨435276343,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1862_0_0v (by simp) n1862_0_0t3
private theorem n1862_0_0j5 : SpanFeatureComponent (atomOwner ⟨1862,by decide⟩) 122 (⟨850141,1382400,by decide,by decide⟩ : ℚ) (⟨435276343,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1862_0_0v (by simp) n1862_0_0t5
private theorem n1862_0_0j6 : SpanFeatureComponent (atomOwner ⟨1862,by decide⟩) 122 (⟨850141,1382400,by decide,by decide⟩ : ℚ) (⟨435276343,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1862_0_0v (fun _ => activeSpan122) n1862_0_0t6
private theorem n1862_0_0j7 : SpanFeatureComponent (atomOwner ⟨1862,by decide⟩) 122 (⟨850141,1382400,by decide,by decide⟩ : ℚ) (⟨435276343,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1862_0_0v (by simp) n1862_0_0t7
private theorem n1862_0_0j8 : SpanFeatureComponent (atomOwner ⟨1862,by decide⟩) 122 (⟨850141,1382400,by decide,by decide⟩ : ℚ) (⟨435276343,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1862_0_0v (by simp) n1862_0_0t8
private theorem n1862_0_0j9 : SpanFeatureComponent (atomOwner ⟨1862,by decide⟩) 122 (⟨850141,1382400,by decide,by decide⟩ : ℚ) (⟨435276343,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1862_0_0v (by simp) n1862_0_0t9
private theorem n1862_0_0j4 : SpanFeatureComponent (atomOwner ⟨1862,by decide⟩) 122 (⟨850141,1382400,by decide,by decide⟩ : ℚ) (⟨435276343,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1862_valid endpointValue1863_valid endpointPass1862_4
private theorem n1862_0_0j10 : SpanFeatureComponent (atomOwner ⟨1862,by decide⟩) 122 (⟨850141,1382400,by decide,by decide⟩ : ℚ) (⟨435276343,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1862_valid endpointValue1863_valid endpointPass1862_10
theorem atomReplay1862 : Numerics.SpanFeatureBounds (atomOwner ⟨1862,by decide⟩) (atomSpan ⟨1862,by decide⟩) (atomLeft ⟨1862,by decide⟩) (atomRight ⟨1862,by decide⟩) := by
  have hs : atomSpan ⟨1862,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1862,by decide⟩ = (⟨850141,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1862,by decide⟩ = (⟨435276343,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1862_0_0j0
  · exact n1862_0_0j1
  · exact n1862_0_0j2
  · exact n1862_0_0j3
  · exact n1862_0_0j4
  · exact n1862_0_0j5
  · exact n1862_0_0j6
  · exact n1862_0_0j7
  · exact n1862_0_0j8
  · exact n1862_0_0j9
  · exact n1862_0_0j10
private theorem n1863_0_0j0 : SpanFeatureComponent (atomOwner ⟨1863,by decide⟩) 122 (⟨435276343,707788800,by decide,by decide⟩ : ℚ) (⟨403037,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1863_0_0v (by simp) n1863_0_0t0
private theorem n1863_0_0j1 : SpanFeatureComponent (atomOwner ⟨1863,by decide⟩) 122 (⟨435276343,707788800,by decide,by decide⟩ : ℚ) (⟨403037,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1863_0_0v (by simp) n1863_0_0t1
private theorem n1863_0_0j2 : SpanFeatureComponent (atomOwner ⟨1863,by decide⟩) 122 (⟨435276343,707788800,by decide,by decide⟩ : ℚ) (⟨403037,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1863_0_0v (by simp) n1863_0_0t2
private theorem n1863_0_0j3 : SpanFeatureComponent (atomOwner ⟨1863,by decide⟩) 122 (⟨435276343,707788800,by decide,by decide⟩ : ℚ) (⟨403037,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1863_0_0v (by simp) n1863_0_0t3
private theorem n1863_0_0j5 : SpanFeatureComponent (atomOwner ⟨1863,by decide⟩) 122 (⟨435276343,707788800,by decide,by decide⟩ : ℚ) (⟨403037,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1863_0_0v (by simp) n1863_0_0t5
private theorem n1863_0_0j6 : SpanFeatureComponent (atomOwner ⟨1863,by decide⟩) 122 (⟨435276343,707788800,by decide,by decide⟩ : ℚ) (⟨403037,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1863_0_0v (fun _ => activeSpan122) n1863_0_0t6
private theorem n1863_0_0j7 : SpanFeatureComponent (atomOwner ⟨1863,by decide⟩) 122 (⟨435276343,707788800,by decide,by decide⟩ : ℚ) (⟨403037,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1863_0_0v (by simp) n1863_0_0t7
private theorem n1863_0_0j8 : SpanFeatureComponent (atomOwner ⟨1863,by decide⟩) 122 (⟨435276343,707788800,by decide,by decide⟩ : ℚ) (⟨403037,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1863_0_0v (by simp) n1863_0_0t8
private theorem n1863_0_0j9 : SpanFeatureComponent (atomOwner ⟨1863,by decide⟩) 122 (⟨435276343,707788800,by decide,by decide⟩ : ℚ) (⟨403037,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1863_0_0v (by simp) n1863_0_0t9
private theorem n1863_0_0j4 : SpanFeatureComponent (atomOwner ⟨1863,by decide⟩) 122 (⟨435276343,707788800,by decide,by decide⟩ : ℚ) (⟨403037,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1863_valid endpointValue1864_valid endpointPass1863_4
private theorem n1863_0_0j10 : SpanFeatureComponent (atomOwner ⟨1863,by decide⟩) 122 (⟨435276343,707788800,by decide,by decide⟩ : ℚ) (⟨403037,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1863_valid endpointValue1864_valid endpointPass1863_10
theorem atomReplay1863 : Numerics.SpanFeatureBounds (atomOwner ⟨1863,by decide⟩) (atomSpan ⟨1863,by decide⟩) (atomLeft ⟨1863,by decide⟩) (atomRight ⟨1863,by decide⟩) := by
  have hs : atomSpan ⟨1863,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1863,by decide⟩ = (⟨435276343,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1863,by decide⟩ = (⟨403037,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1863_0_0j0
  · exact n1863_0_0j1
  · exact n1863_0_0j2
  · exact n1863_0_0j3
  · exact n1863_0_0j4
  · exact n1863_0_0j5
  · exact n1863_0_0j6
  · exact n1863_0_0j7
  · exact n1863_0_0j8
  · exact n1863_0_0j9
  · exact n1863_0_0j10
private theorem n1864_0_0j0 : SpanFeatureComponent (atomOwner ⟨1864,by decide⟩) 122 (⟨403037,655360,by decide,by decide⟩ : ℚ) (⟨435283037,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1864_0_0v (by simp) n1864_0_0t0
private theorem n1864_0_0j1 : SpanFeatureComponent (atomOwner ⟨1864,by decide⟩) 122 (⟨403037,655360,by decide,by decide⟩ : ℚ) (⟨435283037,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1864_0_0v (by simp) n1864_0_0t1
private theorem n1864_0_0j2 : SpanFeatureComponent (atomOwner ⟨1864,by decide⟩) 122 (⟨403037,655360,by decide,by decide⟩ : ℚ) (⟨435283037,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1864_0_0v (by simp) n1864_0_0t2
private theorem n1864_0_0j3 : SpanFeatureComponent (atomOwner ⟨1864,by decide⟩) 122 (⟨403037,655360,by decide,by decide⟩ : ℚ) (⟨435283037,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1864_0_0v (by simp) n1864_0_0t3
private theorem n1864_0_0j5 : SpanFeatureComponent (atomOwner ⟨1864,by decide⟩) 122 (⟨403037,655360,by decide,by decide⟩ : ℚ) (⟨435283037,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1864_0_0v (by simp) n1864_0_0t5
private theorem n1864_0_0j6 : SpanFeatureComponent (atomOwner ⟨1864,by decide⟩) 122 (⟨403037,655360,by decide,by decide⟩ : ℚ) (⟨435283037,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1864_0_0v (fun _ => activeSpan122) n1864_0_0t6
private theorem n1864_0_0j7 : SpanFeatureComponent (atomOwner ⟨1864,by decide⟩) 122 (⟨403037,655360,by decide,by decide⟩ : ℚ) (⟨435283037,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1864_0_0v (by simp) n1864_0_0t7
private theorem n1864_0_0j8 : SpanFeatureComponent (atomOwner ⟨1864,by decide⟩) 122 (⟨403037,655360,by decide,by decide⟩ : ℚ) (⟨435283037,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1864_0_0v (by simp) n1864_0_0t8
private theorem n1864_0_0j9 : SpanFeatureComponent (atomOwner ⟨1864,by decide⟩) 122 (⟨403037,655360,by decide,by decide⟩ : ℚ) (⟨435283037,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1864_0_0v (by simp) n1864_0_0t9
private theorem n1864_0_0j4 : SpanFeatureComponent (atomOwner ⟨1864,by decide⟩) 122 (⟨403037,655360,by decide,by decide⟩ : ℚ) (⟨435283037,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1864_valid endpointValue1865_valid endpointPass1864_4
private theorem n1864_0_0j10 : SpanFeatureComponent (atomOwner ⟨1864,by decide⟩) 122 (⟨403037,655360,by decide,by decide⟩ : ℚ) (⟨435283037,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1864_valid endpointValue1865_valid endpointPass1864_10
theorem atomReplay1864 : Numerics.SpanFeatureBounds (atomOwner ⟨1864,by decide⟩) (atomSpan ⟨1864,by decide⟩) (atomLeft ⟨1864,by decide⟩) (atomRight ⟨1864,by decide⟩) := by
  have hs : atomSpan ⟨1864,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1864,by decide⟩ = (⟨403037,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1864,by decide⟩ = (⟨435283037,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1864_0_0j0
  · exact n1864_0_0j1
  · exact n1864_0_0j2
  · exact n1864_0_0j3
  · exact n1864_0_0j4
  · exact n1864_0_0j5
  · exact n1864_0_0j6
  · exact n1864_0_0j7
  · exact n1864_0_0j8
  · exact n1864_0_0j9
  · exact n1864_0_0j10
private theorem n1865_0_0j0 : SpanFeatureComponent (atomOwner ⟨1865,by decide⟩) 122 (⟨435283037,707788800,by decide,by decide⟩ : ℚ) (⟨6801337,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1865_0_0v (by simp) n1865_0_0t0
private theorem n1865_0_0j1 : SpanFeatureComponent (atomOwner ⟨1865,by decide⟩) 122 (⟨435283037,707788800,by decide,by decide⟩ : ℚ) (⟨6801337,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1865_0_0v (by simp) n1865_0_0t1
private theorem n1865_0_0j2 : SpanFeatureComponent (atomOwner ⟨1865,by decide⟩) 122 (⟨435283037,707788800,by decide,by decide⟩ : ℚ) (⟨6801337,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1865_0_0v (by simp) n1865_0_0t2
private theorem n1865_0_0j3 : SpanFeatureComponent (atomOwner ⟨1865,by decide⟩) 122 (⟨435283037,707788800,by decide,by decide⟩ : ℚ) (⟨6801337,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1865_0_0v (by simp) n1865_0_0t3
private theorem n1865_0_0j5 : SpanFeatureComponent (atomOwner ⟨1865,by decide⟩) 122 (⟨435283037,707788800,by decide,by decide⟩ : ℚ) (⟨6801337,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1865_0_0v (by simp) n1865_0_0t5
private theorem n1865_0_0j6 : SpanFeatureComponent (atomOwner ⟨1865,by decide⟩) 122 (⟨435283037,707788800,by decide,by decide⟩ : ℚ) (⟨6801337,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1865_0_0v (fun _ => activeSpan122) n1865_0_0t6
private theorem n1865_0_0j7 : SpanFeatureComponent (atomOwner ⟨1865,by decide⟩) 122 (⟨435283037,707788800,by decide,by decide⟩ : ℚ) (⟨6801337,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1865_0_0v (by simp) n1865_0_0t7
private theorem n1865_0_0j8 : SpanFeatureComponent (atomOwner ⟨1865,by decide⟩) 122 (⟨435283037,707788800,by decide,by decide⟩ : ℚ) (⟨6801337,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1865_0_0v (by simp) n1865_0_0t8
private theorem n1865_0_0j9 : SpanFeatureComponent (atomOwner ⟨1865,by decide⟩) 122 (⟨435283037,707788800,by decide,by decide⟩ : ℚ) (⟨6801337,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1865_0_0v (by simp) n1865_0_0t9
private theorem n1865_0_0j4 : SpanFeatureComponent (atomOwner ⟨1865,by decide⟩) 122 (⟨435283037,707788800,by decide,by decide⟩ : ℚ) (⟨6801337,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1865_valid endpointValue1866_valid endpointPass1865_4
private theorem n1865_0_0j10 : SpanFeatureComponent (atomOwner ⟨1865,by decide⟩) 122 (⟨435283037,707788800,by decide,by decide⟩ : ℚ) (⟨6801337,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1865_valid endpointValue1866_valid endpointPass1865_10
theorem atomReplay1865 : Numerics.SpanFeatureBounds (atomOwner ⟨1865,by decide⟩) (atomSpan ⟨1865,by decide⟩) (atomLeft ⟨1865,by decide⟩) (atomRight ⟨1865,by decide⟩) := by
  have hs : atomSpan ⟨1865,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1865,by decide⟩ = (⟨435283037,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1865,by decide⟩ = (⟨6801337,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1865_0_0j0
  · exact n1865_0_0j1
  · exact n1865_0_0j2
  · exact n1865_0_0j3
  · exact n1865_0_0j4
  · exact n1865_0_0j5
  · exact n1865_0_0j6
  · exact n1865_0_0j7
  · exact n1865_0_0j8
  · exact n1865_0_0j9
  · exact n1865_0_0j10
private theorem n1866_0_0j0 : SpanFeatureComponent (atomOwner ⟨1866,by decide⟩) 122 (⟨6801337,11059200,by decide,by decide⟩ : ℚ) (⟨54411121,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1866_0_0v (by simp) n1866_0_0t0
private theorem n1866_0_0j1 : SpanFeatureComponent (atomOwner ⟨1866,by decide⟩) 122 (⟨6801337,11059200,by decide,by decide⟩ : ℚ) (⟨54411121,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1866_0_0v (by simp) n1866_0_0t1
private theorem n1866_0_0j2 : SpanFeatureComponent (atomOwner ⟨1866,by decide⟩) 122 (⟨6801337,11059200,by decide,by decide⟩ : ℚ) (⟨54411121,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1866_0_0v (by simp) n1866_0_0t2
private theorem n1866_0_0j3 : SpanFeatureComponent (atomOwner ⟨1866,by decide⟩) 122 (⟨6801337,11059200,by decide,by decide⟩ : ℚ) (⟨54411121,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1866_0_0v (by simp) n1866_0_0t3
private theorem n1866_0_0j5 : SpanFeatureComponent (atomOwner ⟨1866,by decide⟩) 122 (⟨6801337,11059200,by decide,by decide⟩ : ℚ) (⟨54411121,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1866_0_0v (by simp) n1866_0_0t5
private theorem n1866_0_0j6 : SpanFeatureComponent (atomOwner ⟨1866,by decide⟩) 122 (⟨6801337,11059200,by decide,by decide⟩ : ℚ) (⟨54411121,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1866_0_0v (fun _ => activeSpan122) n1866_0_0t6
private theorem n1866_0_0j7 : SpanFeatureComponent (atomOwner ⟨1866,by decide⟩) 122 (⟨6801337,11059200,by decide,by decide⟩ : ℚ) (⟨54411121,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1866_0_0v (by simp) n1866_0_0t7
private theorem n1866_0_0j8 : SpanFeatureComponent (atomOwner ⟨1866,by decide⟩) 122 (⟨6801337,11059200,by decide,by decide⟩ : ℚ) (⟨54411121,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1866_0_0v (by simp) n1866_0_0t8
private theorem n1866_0_0j9 : SpanFeatureComponent (atomOwner ⟨1866,by decide⟩) 122 (⟨6801337,11059200,by decide,by decide⟩ : ℚ) (⟨54411121,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1866_0_0v (by simp) n1866_0_0t9
private theorem n1866_0_0j4 : SpanFeatureComponent (atomOwner ⟨1866,by decide⟩) 122 (⟨6801337,11059200,by decide,by decide⟩ : ℚ) (⟨54411121,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1866_valid endpointValue1867_valid endpointPass1866_4
private theorem n1866_0_0j10 : SpanFeatureComponent (atomOwner ⟨1866,by decide⟩) 122 (⟨6801337,11059200,by decide,by decide⟩ : ℚ) (⟨54411121,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1866_valid endpointValue1867_valid endpointPass1866_10
theorem atomReplay1866 : Numerics.SpanFeatureBounds (atomOwner ⟨1866,by decide⟩) (atomSpan ⟨1866,by decide⟩) (atomLeft ⟨1866,by decide⟩) (atomRight ⟨1866,by decide⟩) := by
  have hs : atomSpan ⟨1866,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1866,by decide⟩ = (⟨6801337,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1866,by decide⟩ = (⟨54411121,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1866_0_0j0
  · exact n1866_0_0j1
  · exact n1866_0_0j2
  · exact n1866_0_0j3
  · exact n1866_0_0j4
  · exact n1866_0_0j5
  · exact n1866_0_0j6
  · exact n1866_0_0j7
  · exact n1866_0_0j8
  · exact n1866_0_0j9
  · exact n1866_0_0j10
private theorem n1867_0_0j0 : SpanFeatureComponent (atomOwner ⟨1867,by decide⟩) 122 (⟨54411121,88473600,by decide,by decide⟩ : ℚ) (⟨123,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1867_0_0v (by simp) n1867_0_0t0
private theorem n1867_0_0j1 : SpanFeatureComponent (atomOwner ⟨1867,by decide⟩) 122 (⟨54411121,88473600,by decide,by decide⟩ : ℚ) (⟨123,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1867_0_0v (by simp) n1867_0_0t1
private theorem n1867_0_0j2 : SpanFeatureComponent (atomOwner ⟨1867,by decide⟩) 122 (⟨54411121,88473600,by decide,by decide⟩ : ℚ) (⟨123,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1867_0_0v (by simp) n1867_0_0t2
private theorem n1867_0_0j3 : SpanFeatureComponent (atomOwner ⟨1867,by decide⟩) 122 (⟨54411121,88473600,by decide,by decide⟩ : ℚ) (⟨123,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1867_0_0v (by simp) n1867_0_0t3
private theorem n1867_0_0j5 : SpanFeatureComponent (atomOwner ⟨1867,by decide⟩) 122 (⟨54411121,88473600,by decide,by decide⟩ : ℚ) (⟨123,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1867_0_0v (by simp) n1867_0_0t5
private theorem n1867_0_0j6 : SpanFeatureComponent (atomOwner ⟨1867,by decide⟩) 122 (⟨54411121,88473600,by decide,by decide⟩ : ℚ) (⟨123,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1867_0_0v (fun _ => activeSpan122) n1867_0_0t6
private theorem n1867_0_0j7 : SpanFeatureComponent (atomOwner ⟨1867,by decide⟩) 122 (⟨54411121,88473600,by decide,by decide⟩ : ℚ) (⟨123,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1867_0_0v (by simp) n1867_0_0t7
private theorem n1867_0_0j8 : SpanFeatureComponent (atomOwner ⟨1867,by decide⟩) 122 (⟨54411121,88473600,by decide,by decide⟩ : ℚ) (⟨123,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1867_0_0v (by simp) n1867_0_0t8
private theorem n1867_0_0j9 : SpanFeatureComponent (atomOwner ⟨1867,by decide⟩) 122 (⟨54411121,88473600,by decide,by decide⟩ : ℚ) (⟨123,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1867_0_0v (by simp) n1867_0_0t9
private theorem n1867_0_0j4 : SpanFeatureComponent (atomOwner ⟨1867,by decide⟩) 122 (⟨54411121,88473600,by decide,by decide⟩ : ℚ) (⟨123,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1867_valid endpointValue1868_valid endpointPass1867_4
private theorem n1867_0_0j10 : SpanFeatureComponent (atomOwner ⟨1867,by decide⟩) 122 (⟨54411121,88473600,by decide,by decide⟩ : ℚ) (⟨123,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1867_valid endpointValue1868_valid endpointPass1867_10
theorem atomReplay1867 : Numerics.SpanFeatureBounds (atomOwner ⟨1867,by decide⟩) (atomSpan ⟨1867,by decide⟩) (atomLeft ⟨1867,by decide⟩) (atomRight ⟨1867,by decide⟩) := by
  have hs : atomSpan ⟨1867,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1867,by decide⟩ = (⟨54411121,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1867,by decide⟩ = (⟨123,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1867_0_0j0
  · exact n1867_0_0j1
  · exact n1867_0_0j2
  · exact n1867_0_0j3
  · exact n1867_0_0j4
  · exact n1867_0_0j5
  · exact n1867_0_0j6
  · exact n1867_0_0j7
  · exact n1867_0_0j8
  · exact n1867_0_0j9
  · exact n1867_0_0j10
private theorem n1868_0_0j0 : SpanFeatureComponent (atomOwner ⟨1868,by decide⟩) 123 (⟨123,200,by decide,by decide⟩ : ℚ) (⟨54411407,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1868_0_0v (by simp) n1868_0_0t0
private theorem n1868_0_0j1 : SpanFeatureComponent (atomOwner ⟨1868,by decide⟩) 123 (⟨123,200,by decide,by decide⟩ : ℚ) (⟨54411407,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1868_0_0v (by simp) n1868_0_0t1
private theorem n1868_0_0j2 : SpanFeatureComponent (atomOwner ⟨1868,by decide⟩) 123 (⟨123,200,by decide,by decide⟩ : ℚ) (⟨54411407,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1868_0_0v (by simp) n1868_0_0t2
private theorem n1868_0_0j3 : SpanFeatureComponent (atomOwner ⟨1868,by decide⟩) 123 (⟨123,200,by decide,by decide⟩ : ℚ) (⟨54411407,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1868_0_0v (by simp) n1868_0_0t3
private theorem n1868_0_0j5 : SpanFeatureComponent (atomOwner ⟨1868,by decide⟩) 123 (⟨123,200,by decide,by decide⟩ : ℚ) (⟨54411407,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1868_0_0v (by simp) n1868_0_0t5
private theorem n1868_0_0j6 : SpanFeatureComponent (atomOwner ⟨1868,by decide⟩) 123 (⟨123,200,by decide,by decide⟩ : ℚ) (⟨54411407,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1868_0_0v (fun _ => activeSpan123) n1868_0_0t6
private theorem n1868_0_0j7 : SpanFeatureComponent (atomOwner ⟨1868,by decide⟩) 123 (⟨123,200,by decide,by decide⟩ : ℚ) (⟨54411407,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1868_0_0v (by simp) n1868_0_0t7
private theorem n1868_0_0j8 : SpanFeatureComponent (atomOwner ⟨1868,by decide⟩) 123 (⟨123,200,by decide,by decide⟩ : ℚ) (⟨54411407,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1868_0_0v (by simp) n1868_0_0t8
private theorem n1868_0_0j9 : SpanFeatureComponent (atomOwner ⟨1868,by decide⟩) 123 (⟨123,200,by decide,by decide⟩ : ℚ) (⟨54411407,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1868_0_0v (by simp) n1868_0_0t9
private theorem n1868_0_0j4 : SpanFeatureComponent (atomOwner ⟨1868,by decide⟩) 123 (⟨123,200,by decide,by decide⟩ : ℚ) (⟨54411407,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1868_valid endpointValue1869_valid endpointPass1868_4
private theorem n1868_0_0j10 : SpanFeatureComponent (atomOwner ⟨1868,by decide⟩) 123 (⟨123,200,by decide,by decide⟩ : ℚ) (⟨54411407,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1868_valid endpointValue1869_valid endpointPass1868_10
theorem atomReplay1868 : Numerics.SpanFeatureBounds (atomOwner ⟨1868,by decide⟩) (atomSpan ⟨1868,by decide⟩) (atomLeft ⟨1868,by decide⟩) (atomRight ⟨1868,by decide⟩) := by
  have hs : atomSpan ⟨1868,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1868,by decide⟩ = (⟨123,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1868,by decide⟩ = (⟨54411407,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1868_0_0j0
  · exact n1868_0_0j1
  · exact n1868_0_0j2
  · exact n1868_0_0j3
  · exact n1868_0_0j4
  · exact n1868_0_0j5
  · exact n1868_0_0j6
  · exact n1868_0_0j7
  · exact n1868_0_0j8
  · exact n1868_0_0j9
  · exact n1868_0_0j10
private theorem n1869_0_0j0 : SpanFeatureComponent (atomOwner ⟨1869,by decide⟩) 123 (⟨54411407,88473600,by decide,by decide⟩ : ℚ) (⟨6801479,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1869_0_0v (by simp) n1869_0_0t0
private theorem n1869_0_0j1 : SpanFeatureComponent (atomOwner ⟨1869,by decide⟩) 123 (⟨54411407,88473600,by decide,by decide⟩ : ℚ) (⟨6801479,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1869_0_0v (by simp) n1869_0_0t1
private theorem n1869_0_0j2 : SpanFeatureComponent (atomOwner ⟨1869,by decide⟩) 123 (⟨54411407,88473600,by decide,by decide⟩ : ℚ) (⟨6801479,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1869_0_0v (by simp) n1869_0_0t2
private theorem n1869_0_0j3 : SpanFeatureComponent (atomOwner ⟨1869,by decide⟩) 123 (⟨54411407,88473600,by decide,by decide⟩ : ℚ) (⟨6801479,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1869_0_0v (by simp) n1869_0_0t3
private theorem n1869_0_0j5 : SpanFeatureComponent (atomOwner ⟨1869,by decide⟩) 123 (⟨54411407,88473600,by decide,by decide⟩ : ℚ) (⟨6801479,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1869_0_0v (by simp) n1869_0_0t5
private theorem n1869_0_0j6 : SpanFeatureComponent (atomOwner ⟨1869,by decide⟩) 123 (⟨54411407,88473600,by decide,by decide⟩ : ℚ) (⟨6801479,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1869_0_0v (fun _ => activeSpan123) n1869_0_0t6
private theorem n1869_0_0j7 : SpanFeatureComponent (atomOwner ⟨1869,by decide⟩) 123 (⟨54411407,88473600,by decide,by decide⟩ : ℚ) (⟨6801479,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1869_0_0v (by simp) n1869_0_0t7
private theorem n1869_0_0j8 : SpanFeatureComponent (atomOwner ⟨1869,by decide⟩) 123 (⟨54411407,88473600,by decide,by decide⟩ : ℚ) (⟨6801479,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1869_0_0v (by simp) n1869_0_0t8
private theorem n1869_0_0j9 : SpanFeatureComponent (atomOwner ⟨1869,by decide⟩) 123 (⟨54411407,88473600,by decide,by decide⟩ : ℚ) (⟨6801479,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1869_0_0v (by simp) n1869_0_0t9
private theorem n1869_0_0j4 : SpanFeatureComponent (atomOwner ⟨1869,by decide⟩) 123 (⟨54411407,88473600,by decide,by decide⟩ : ℚ) (⟨6801479,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1869_valid endpointValue1870_valid endpointPass1869_4
private theorem n1869_0_0j10 : SpanFeatureComponent (atomOwner ⟨1869,by decide⟩) 123 (⟨54411407,88473600,by decide,by decide⟩ : ℚ) (⟨6801479,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1869_valid endpointValue1870_valid endpointPass1869_10
theorem atomReplay1869 : Numerics.SpanFeatureBounds (atomOwner ⟨1869,by decide⟩) (atomSpan ⟨1869,by decide⟩) (atomLeft ⟨1869,by decide⟩) (atomRight ⟨1869,by decide⟩) := by
  have hs : atomSpan ⟨1869,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1869,by decide⟩ = (⟨54411407,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1869,by decide⟩ = (⟨6801479,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1869_0_0j0
  · exact n1869_0_0j1
  · exact n1869_0_0j2
  · exact n1869_0_0j3
  · exact n1869_0_0j4
  · exact n1869_0_0j5
  · exact n1869_0_0j6
  · exact n1869_0_0j7
  · exact n1869_0_0j8
  · exact n1869_0_0j9
  · exact n1869_0_0j10
private theorem n1870_0_0j0 : SpanFeatureComponent (atomOwner ⟨1870,by decide⟩) 123 (⟨6801479,11059200,by decide,by decide⟩ : ℚ) (⟨435297187,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1870_0_0v (by simp) n1870_0_0t0
private theorem n1870_0_0j1 : SpanFeatureComponent (atomOwner ⟨1870,by decide⟩) 123 (⟨6801479,11059200,by decide,by decide⟩ : ℚ) (⟨435297187,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1870_0_0v (by simp) n1870_0_0t1
private theorem n1870_0_0j2 : SpanFeatureComponent (atomOwner ⟨1870,by decide⟩) 123 (⟨6801479,11059200,by decide,by decide⟩ : ℚ) (⟨435297187,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1870_0_0v (by simp) n1870_0_0t2
private theorem n1870_0_0j3 : SpanFeatureComponent (atomOwner ⟨1870,by decide⟩) 123 (⟨6801479,11059200,by decide,by decide⟩ : ℚ) (⟨435297187,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1870_0_0v (by simp) n1870_0_0t3
private theorem n1870_0_0j5 : SpanFeatureComponent (atomOwner ⟨1870,by decide⟩) 123 (⟨6801479,11059200,by decide,by decide⟩ : ℚ) (⟨435297187,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1870_0_0v (by simp) n1870_0_0t5
private theorem n1870_0_0j6 : SpanFeatureComponent (atomOwner ⟨1870,by decide⟩) 123 (⟨6801479,11059200,by decide,by decide⟩ : ℚ) (⟨435297187,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1870_0_0v (fun _ => activeSpan123) n1870_0_0t6
private theorem n1870_0_0j7 : SpanFeatureComponent (atomOwner ⟨1870,by decide⟩) 123 (⟨6801479,11059200,by decide,by decide⟩ : ℚ) (⟨435297187,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1870_0_0v (by simp) n1870_0_0t7
private theorem n1870_0_0j8 : SpanFeatureComponent (atomOwner ⟨1870,by decide⟩) 123 (⟨6801479,11059200,by decide,by decide⟩ : ℚ) (⟨435297187,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1870_0_0v (by simp) n1870_0_0t8
private theorem n1870_0_0j9 : SpanFeatureComponent (atomOwner ⟨1870,by decide⟩) 123 (⟨6801479,11059200,by decide,by decide⟩ : ℚ) (⟨435297187,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1870_0_0v (by simp) n1870_0_0t9
private theorem n1870_0_0j4 : SpanFeatureComponent (atomOwner ⟨1870,by decide⟩) 123 (⟨6801479,11059200,by decide,by decide⟩ : ℚ) (⟨435297187,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1870_valid endpointValue1871_valid endpointPass1870_4
private theorem n1870_0_0j10 : SpanFeatureComponent (atomOwner ⟨1870,by decide⟩) 123 (⟨6801479,11059200,by decide,by decide⟩ : ℚ) (⟨435297187,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1870_valid endpointValue1871_valid endpointPass1870_10
theorem atomReplay1870 : Numerics.SpanFeatureBounds (atomOwner ⟨1870,by decide⟩) (atomSpan ⟨1870,by decide⟩) (atomLeft ⟨1870,by decide⟩) (atomRight ⟨1870,by decide⟩) := by
  have hs : atomSpan ⟨1870,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1870,by decide⟩ = (⟨6801479,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1870,by decide⟩ = (⟨435297187,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1870_0_0j0
  · exact n1870_0_0j1
  · exact n1870_0_0j2
  · exact n1870_0_0j3
  · exact n1870_0_0j4
  · exact n1870_0_0j5
  · exact n1870_0_0j6
  · exact n1870_0_0j7
  · exact n1870_0_0j8
  · exact n1870_0_0j9
  · exact n1870_0_0j10
private theorem n1871_0_0j0 : SpanFeatureComponent (atomOwner ⟨1871,by decide⟩) 123 (⟨435297187,707788800,by decide,by decide⟩ : ℚ) (⟨2015279,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1871_0_0v (by simp) n1871_0_0t0
private theorem n1871_0_0j1 : SpanFeatureComponent (atomOwner ⟨1871,by decide⟩) 123 (⟨435297187,707788800,by decide,by decide⟩ : ℚ) (⟨2015279,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1871_0_0v (by simp) n1871_0_0t1
private theorem n1871_0_0j2 : SpanFeatureComponent (atomOwner ⟨1871,by decide⟩) 123 (⟨435297187,707788800,by decide,by decide⟩ : ℚ) (⟨2015279,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1871_0_0v (by simp) n1871_0_0t2
private theorem n1871_0_0j3 : SpanFeatureComponent (atomOwner ⟨1871,by decide⟩) 123 (⟨435297187,707788800,by decide,by decide⟩ : ℚ) (⟨2015279,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1871_0_0v (by simp) n1871_0_0t3
private theorem n1871_0_0j5 : SpanFeatureComponent (atomOwner ⟨1871,by decide⟩) 123 (⟨435297187,707788800,by decide,by decide⟩ : ℚ) (⟨2015279,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1871_0_0v (by simp) n1871_0_0t5
private theorem n1871_0_0j6 : SpanFeatureComponent (atomOwner ⟨1871,by decide⟩) 123 (⟨435297187,707788800,by decide,by decide⟩ : ℚ) (⟨2015279,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1871_0_0v (fun _ => activeSpan123) n1871_0_0t6
private theorem n1871_0_0j7 : SpanFeatureComponent (atomOwner ⟨1871,by decide⟩) 123 (⟨435297187,707788800,by decide,by decide⟩ : ℚ) (⟨2015279,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1871_0_0v (by simp) n1871_0_0t7
private theorem n1871_0_0j8 : SpanFeatureComponent (atomOwner ⟨1871,by decide⟩) 123 (⟨435297187,707788800,by decide,by decide⟩ : ℚ) (⟨2015279,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1871_0_0v (by simp) n1871_0_0t8
private theorem n1871_0_0j9 : SpanFeatureComponent (atomOwner ⟨1871,by decide⟩) 123 (⟨435297187,707788800,by decide,by decide⟩ : ℚ) (⟨2015279,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1871_0_0v (by simp) n1871_0_0t9
private theorem n1871_0_0j4 : SpanFeatureComponent (atomOwner ⟨1871,by decide⟩) 123 (⟨435297187,707788800,by decide,by decide⟩ : ℚ) (⟨2015279,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1871_valid endpointValue1872_valid endpointPass1871_4
private theorem n1871_0_0j10 : SpanFeatureComponent (atomOwner ⟨1871,by decide⟩) 123 (⟨435297187,707788800,by decide,by decide⟩ : ℚ) (⟨2015279,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1871_valid endpointValue1872_valid endpointPass1871_10
theorem atomReplay1871 : Numerics.SpanFeatureBounds (atomOwner ⟨1871,by decide⟩) (atomSpan ⟨1871,by decide⟩) (atomLeft ⟨1871,by decide⟩) (atomRight ⟨1871,by decide⟩) := by
  have hs : atomSpan ⟨1871,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1871,by decide⟩ = (⟨435297187,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1871,by decide⟩ = (⟨2015279,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1871_0_0j0
  · exact n1871_0_0j1
  · exact n1871_0_0j2
  · exact n1871_0_0j3
  · exact n1871_0_0j4
  · exact n1871_0_0j5
  · exact n1871_0_0j6
  · exact n1871_0_0j7
  · exact n1871_0_0j8
  · exact n1871_0_0j9
  · exact n1871_0_0j10
private theorem n1872_0_0j0 : SpanFeatureComponent (atomOwner ⟨1872,by decide⟩) 123 (⟨2015279,3276800,by decide,by decide⟩ : ℚ) (⟨435303881,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1872_0_0v (by simp) n1872_0_0t0
private theorem n1872_0_0j1 : SpanFeatureComponent (atomOwner ⟨1872,by decide⟩) 123 (⟨2015279,3276800,by decide,by decide⟩ : ℚ) (⟨435303881,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1872_0_0v (by simp) n1872_0_0t1
private theorem n1872_0_0j2 : SpanFeatureComponent (atomOwner ⟨1872,by decide⟩) 123 (⟨2015279,3276800,by decide,by decide⟩ : ℚ) (⟨435303881,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1872_0_0v (by simp) n1872_0_0t2
private theorem n1872_0_0j3 : SpanFeatureComponent (atomOwner ⟨1872,by decide⟩) 123 (⟨2015279,3276800,by decide,by decide⟩ : ℚ) (⟨435303881,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1872_0_0v (by simp) n1872_0_0t3
private theorem n1872_0_0j5 : SpanFeatureComponent (atomOwner ⟨1872,by decide⟩) 123 (⟨2015279,3276800,by decide,by decide⟩ : ℚ) (⟨435303881,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1872_0_0v (by simp) n1872_0_0t5
private theorem n1872_0_0j6 : SpanFeatureComponent (atomOwner ⟨1872,by decide⟩) 123 (⟨2015279,3276800,by decide,by decide⟩ : ℚ) (⟨435303881,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1872_0_0v (fun _ => activeSpan123) n1872_0_0t6
private theorem n1872_0_0j7 : SpanFeatureComponent (atomOwner ⟨1872,by decide⟩) 123 (⟨2015279,3276800,by decide,by decide⟩ : ℚ) (⟨435303881,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1872_0_0v (by simp) n1872_0_0t7
private theorem n1872_0_0j8 : SpanFeatureComponent (atomOwner ⟨1872,by decide⟩) 123 (⟨2015279,3276800,by decide,by decide⟩ : ℚ) (⟨435303881,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1872_0_0v (by simp) n1872_0_0t8
private theorem n1872_0_0j9 : SpanFeatureComponent (atomOwner ⟨1872,by decide⟩) 123 (⟨2015279,3276800,by decide,by decide⟩ : ℚ) (⟨435303881,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1872_0_0v (by simp) n1872_0_0t9
private theorem n1872_0_0j4 : SpanFeatureComponent (atomOwner ⟨1872,by decide⟩) 123 (⟨2015279,3276800,by decide,by decide⟩ : ℚ) (⟨435303881,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1872_valid endpointValue1873_valid endpointPass1872_4
private theorem n1872_0_0j10 : SpanFeatureComponent (atomOwner ⟨1872,by decide⟩) 123 (⟨2015279,3276800,by decide,by decide⟩ : ℚ) (⟨435303881,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1872_valid endpointValue1873_valid endpointPass1872_10
theorem atomReplay1872 : Numerics.SpanFeatureBounds (atomOwner ⟨1872,by decide⟩) (atomSpan ⟨1872,by decide⟩) (atomLeft ⟨1872,by decide⟩) (atomRight ⟨1872,by decide⟩) := by
  have hs : atomSpan ⟨1872,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1872,by decide⟩ = (⟨2015279,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1872,by decide⟩ = (⟨435303881,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1872_0_0j0
  · exact n1872_0_0j1
  · exact n1872_0_0j2
  · exact n1872_0_0j3
  · exact n1872_0_0j4
  · exact n1872_0_0j5
  · exact n1872_0_0j6
  · exact n1872_0_0j7
  · exact n1872_0_0j8
  · exact n1872_0_0j9
  · exact n1872_0_0j10
private theorem n1873_0_0j0 : SpanFeatureComponent (atomOwner ⟨1873,by decide⟩) 123 (⟨435303881,707788800,by decide,by decide⟩ : ℚ) (⟨128979523,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1873_0_0v (by simp) n1873_0_0t0
private theorem n1873_0_0j1 : SpanFeatureComponent (atomOwner ⟨1873,by decide⟩) 123 (⟨435303881,707788800,by decide,by decide⟩ : ℚ) (⟨128979523,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1873_0_0v (by simp) n1873_0_0t1
private theorem n1873_0_0j2 : SpanFeatureComponent (atomOwner ⟨1873,by decide⟩) 123 (⟨435303881,707788800,by decide,by decide⟩ : ℚ) (⟨128979523,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1873_0_0v (by simp) n1873_0_0t2
private theorem n1873_0_0j3 : SpanFeatureComponent (atomOwner ⟨1873,by decide⟩) 123 (⟨435303881,707788800,by decide,by decide⟩ : ℚ) (⟨128979523,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1873_0_0v (by simp) n1873_0_0t3
private theorem n1873_0_0j5 : SpanFeatureComponent (atomOwner ⟨1873,by decide⟩) 123 (⟨435303881,707788800,by decide,by decide⟩ : ℚ) (⟨128979523,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1873_0_0v (by simp) n1873_0_0t5
private theorem n1873_0_0j6 : SpanFeatureComponent (atomOwner ⟨1873,by decide⟩) 123 (⟨435303881,707788800,by decide,by decide⟩ : ℚ) (⟨128979523,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1873_0_0v (fun _ => activeSpan123) n1873_0_0t6
private theorem n1873_0_0j7 : SpanFeatureComponent (atomOwner ⟨1873,by decide⟩) 123 (⟨435303881,707788800,by decide,by decide⟩ : ℚ) (⟨128979523,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1873_0_0v (by simp) n1873_0_0t7
private theorem n1873_0_0j8 : SpanFeatureComponent (atomOwner ⟨1873,by decide⟩) 123 (⟨435303881,707788800,by decide,by decide⟩ : ℚ) (⟨128979523,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1873_0_0v (by simp) n1873_0_0t8
private theorem n1873_0_0j9 : SpanFeatureComponent (atomOwner ⟨1873,by decide⟩) 123 (⟨435303881,707788800,by decide,by decide⟩ : ℚ) (⟨128979523,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1873_0_0v (by simp) n1873_0_0t9
private theorem n1873_0_0j4 : SpanFeatureComponent (atomOwner ⟨1873,by decide⟩) 123 (⟨435303881,707788800,by decide,by decide⟩ : ℚ) (⟨128979523,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1873_valid endpointValue1874_valid endpointPass1873_4
private theorem n1873_0_0j10 : SpanFeatureComponent (atomOwner ⟨1873,by decide⟩) 123 (⟨435303881,707788800,by decide,by decide⟩ : ℚ) (⟨128979523,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1873_valid endpointValue1874_valid endpointPass1873_10
theorem atomReplay1873 : Numerics.SpanFeatureBounds (atomOwner ⟨1873,by decide⟩) (atomSpan ⟨1873,by decide⟩) (atomLeft ⟨1873,by decide⟩) (atomRight ⟨1873,by decide⟩) := by
  have hs : atomSpan ⟨1873,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1873,by decide⟩ = (⟨435303881,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1873,by decide⟩ = (⟨128979523,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1873_0_0j0
  · exact n1873_0_0j1
  · exact n1873_0_0j2
  · exact n1873_0_0j3
  · exact n1873_0_0j4
  · exact n1873_0_0j5
  · exact n1873_0_0j6
  · exact n1873_0_0j7
  · exact n1873_0_0j8
  · exact n1873_0_0j9
  · exact n1873_0_0j10
private theorem n1874_0_0j0 : SpanFeatureComponent (atomOwner ⟨1874,by decide⟩) 123 (⟨128979523,209715200,by decide,by decide⟩ : ℚ) (⟨850211,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1874_0_0v (by simp) n1874_0_0t0
private theorem n1874_0_0j1 : SpanFeatureComponent (atomOwner ⟨1874,by decide⟩) 123 (⟨128979523,209715200,by decide,by decide⟩ : ℚ) (⟨850211,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1874_0_0v (by simp) n1874_0_0t1
private theorem n1874_0_0j2 : SpanFeatureComponent (atomOwner ⟨1874,by decide⟩) 123 (⟨128979523,209715200,by decide,by decide⟩ : ℚ) (⟨850211,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1874_0_0v (by simp) n1874_0_0t2
private theorem n1874_0_0j3 : SpanFeatureComponent (atomOwner ⟨1874,by decide⟩) 123 (⟨128979523,209715200,by decide,by decide⟩ : ℚ) (⟨850211,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1874_0_0v (by simp) n1874_0_0t3
private theorem n1874_0_0j5 : SpanFeatureComponent (atomOwner ⟨1874,by decide⟩) 123 (⟨128979523,209715200,by decide,by decide⟩ : ℚ) (⟨850211,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1874_0_0v (by simp) n1874_0_0t5
private theorem n1874_0_0j6 : SpanFeatureComponent (atomOwner ⟨1874,by decide⟩) 123 (⟨128979523,209715200,by decide,by decide⟩ : ℚ) (⟨850211,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1874_0_0v (fun _ => activeSpan123) n1874_0_0t6
private theorem n1874_0_0j7 : SpanFeatureComponent (atomOwner ⟨1874,by decide⟩) 123 (⟨128979523,209715200,by decide,by decide⟩ : ℚ) (⟨850211,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1874_0_0v (by simp) n1874_0_0t7
private theorem n1874_0_0j8 : SpanFeatureComponent (atomOwner ⟨1874,by decide⟩) 123 (⟨128979523,209715200,by decide,by decide⟩ : ℚ) (⟨850211,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1874_0_0v (by simp) n1874_0_0t8
private theorem n1874_0_0j9 : SpanFeatureComponent (atomOwner ⟨1874,by decide⟩) 123 (⟨128979523,209715200,by decide,by decide⟩ : ℚ) (⟨850211,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1874_0_0v (by simp) n1874_0_0t9
private theorem n1874_0_0j4 : SpanFeatureComponent (atomOwner ⟨1874,by decide⟩) 123 (⟨128979523,209715200,by decide,by decide⟩ : ℚ) (⟨850211,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1874_valid endpointValue1875_valid endpointPass1874_4
private theorem n1874_0_0j10 : SpanFeatureComponent (atomOwner ⟨1874,by decide⟩) 123 (⟨128979523,209715200,by decide,by decide⟩ : ℚ) (⟨850211,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1874_valid endpointValue1875_valid endpointPass1874_10
theorem atomReplay1874 : Numerics.SpanFeatureBounds (atomOwner ⟨1874,by decide⟩) (atomSpan ⟨1874,by decide⟩) (atomLeft ⟨1874,by decide⟩) (atomRight ⟨1874,by decide⟩) := by
  have hs : atomSpan ⟨1874,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1874,by decide⟩ = (⟨128979523,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1874,by decide⟩ = (⟨850211,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1874_0_0j0
  · exact n1874_0_0j1
  · exact n1874_0_0j2
  · exact n1874_0_0j3
  · exact n1874_0_0j4
  · exact n1874_0_0j5
  · exact n1874_0_0j6
  · exact n1874_0_0j7
  · exact n1874_0_0j8
  · exact n1874_0_0j9
  · exact n1874_0_0j10
private theorem n1875_0_0j0 : SpanFeatureComponent (atomOwner ⟨1875,by decide⟩) 123 (⟨850211,1382400,by decide,by decide⟩ : ℚ) (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1875_0_0v (by simp) n1875_0_0t0
private theorem n1875_0_0j1 : SpanFeatureComponent (atomOwner ⟨1875,by decide⟩) 123 (⟨850211,1382400,by decide,by decide⟩ : ℚ) (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1875_0_0v (by simp) n1875_0_0t1
private theorem n1875_0_0j2 : SpanFeatureComponent (atomOwner ⟨1875,by decide⟩) 123 (⟨850211,1382400,by decide,by decide⟩ : ℚ) (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1875_0_0v (by simp) n1875_0_0t2
private theorem n1875_0_0j3 : SpanFeatureComponent (atomOwner ⟨1875,by decide⟩) 123 (⟨850211,1382400,by decide,by decide⟩ : ℚ) (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1875_0_0v (by simp) n1875_0_0t3
private theorem n1875_0_0j5 : SpanFeatureComponent (atomOwner ⟨1875,by decide⟩) 123 (⟨850211,1382400,by decide,by decide⟩ : ℚ) (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1875_0_0v (by simp) n1875_0_0t5
private theorem n1875_0_0j6 : SpanFeatureComponent (atomOwner ⟨1875,by decide⟩) 123 (⟨850211,1382400,by decide,by decide⟩ : ℚ) (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1875_0_0v (fun _ => activeSpan123) n1875_0_0t6
private theorem n1875_0_0j7 : SpanFeatureComponent (atomOwner ⟨1875,by decide⟩) 123 (⟨850211,1382400,by decide,by decide⟩ : ℚ) (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1875_0_0v (by simp) n1875_0_0t7
private theorem n1875_0_0j8 : SpanFeatureComponent (atomOwner ⟨1875,by decide⟩) 123 (⟨850211,1382400,by decide,by decide⟩ : ℚ) (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1875_0_0v (by simp) n1875_0_0t8
private theorem n1875_0_0j9 : SpanFeatureComponent (atomOwner ⟨1875,by decide⟩) 123 (⟨850211,1382400,by decide,by decide⟩ : ℚ) (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1875_0_0v (by simp) n1875_0_0t9
private theorem n1875_0_0j4 : SpanFeatureComponent (atomOwner ⟨1875,by decide⟩) 123 (⟨850211,1382400,by decide,by decide⟩ : ℚ) (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1875_valid endpointValue1876_valid endpointPass1875_4
private theorem n1875_0_0j10 : SpanFeatureComponent (atomOwner ⟨1875,by decide⟩) 123 (⟨850211,1382400,by decide,by decide⟩ : ℚ) (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1875_valid endpointValue1876_valid endpointPass1875_10
theorem atomReplay1875 : Numerics.SpanFeatureBounds (atomOwner ⟨1875,by decide⟩) (atomSpan ⟨1875,by decide⟩) (atomLeft ⟨1875,by decide⟩) (atomRight ⟨1875,by decide⟩) := by
  have hs : atomSpan ⟨1875,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1875,by decide⟩ = (⟨850211,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1875,by decide⟩ = (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1875_0_0j0
  · exact n1875_0_0j1
  · exact n1875_0_0j2
  · exact n1875_0_0j3
  · exact n1875_0_0j4
  · exact n1875_0_0j5
  · exact n1875_0_0j6
  · exact n1875_0_0j7
  · exact n1875_0_0j8
  · exact n1875_0_0j9
  · exact n1875_0_0j10
private theorem n1876_0_0j0 : SpanFeatureComponent (atomOwner ⟨1876,by decide⟩) 123 (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) (⟨16122693,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1876_0_0v (by simp) n1876_0_0t0
private theorem n1876_0_0j1 : SpanFeatureComponent (atomOwner ⟨1876,by decide⟩) 123 (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) (⟨16122693,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1876_0_0v (by simp) n1876_0_0t1
private theorem n1876_0_0j2 : SpanFeatureComponent (atomOwner ⟨1876,by decide⟩) 123 (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) (⟨16122693,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1876_0_0v (by simp) n1876_0_0t2
private theorem n1876_0_0j3 : SpanFeatureComponent (atomOwner ⟨1876,by decide⟩) 123 (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) (⟨16122693,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1876_0_0v (by simp) n1876_0_0t3
private theorem n1876_0_0j5 : SpanFeatureComponent (atomOwner ⟨1876,by decide⟩) 123 (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) (⟨16122693,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1876_0_0v (by simp) n1876_0_0t5
private theorem n1876_0_0j6 : SpanFeatureComponent (atomOwner ⟨1876,by decide⟩) 123 (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) (⟨16122693,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1876_0_0v (fun _ => activeSpan123) n1876_0_0t6
private theorem n1876_0_0j7 : SpanFeatureComponent (atomOwner ⟨1876,by decide⟩) 123 (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) (⟨16122693,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1876_0_0v (by simp) n1876_0_0t7
private theorem n1876_0_0j8 : SpanFeatureComponent (atomOwner ⟨1876,by decide⟩) 123 (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) (⟨16122693,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1876_0_0v (by simp) n1876_0_0t8
private theorem n1876_0_0j9 : SpanFeatureComponent (atomOwner ⟨1876,by decide⟩) 123 (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) (⟨16122693,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1876_0_0v (by simp) n1876_0_0t9
private theorem n1876_0_0j4 : SpanFeatureComponent (atomOwner ⟨1876,by decide⟩) 123 (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) (⟨16122693,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1876_valid endpointValue1877_valid endpointPass1876_4
private theorem n1876_0_0j10 : SpanFeatureComponent (atomOwner ⟨1876,by decide⟩) 123 (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) (⟨16122693,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1876_valid endpointValue1877_valid endpointPass1876_10
theorem atomReplay1876 : Numerics.SpanFeatureBounds (atomOwner ⟨1876,by decide⟩) (atomSpan ⟨1876,by decide⟩) (atomLeft ⟨1876,by decide⟩) (atomRight ⟨1876,by decide⟩) := by
  have hs : atomSpan ⟨1876,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1876,by decide⟩ = (⟨3482482447,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1876,by decide⟩ = (⟨16122693,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1876_0_0j0
  · exact n1876_0_0j1
  · exact n1876_0_0j2
  · exact n1876_0_0j3
  · exact n1876_0_0j4
  · exact n1876_0_0j5
  · exact n1876_0_0j6
  · exact n1876_0_0j7
  · exact n1876_0_0j8
  · exact n1876_0_0j9
  · exact n1876_0_0j10
private theorem n1877_0_0j0 : SpanFeatureComponent (atomOwner ⟨1877,by decide⟩) 123 (⟨16122693,26214400,by decide,by decide⟩ : ℚ) (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1877_0_0v (by simp) n1877_0_0t0
private theorem n1877_0_0j1 : SpanFeatureComponent (atomOwner ⟨1877,by decide⟩) 123 (⟨16122693,26214400,by decide,by decide⟩ : ℚ) (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1877_0_0v (by simp) n1877_0_0t1
private theorem n1877_0_0j2 : SpanFeatureComponent (atomOwner ⟨1877,by decide⟩) 123 (⟨16122693,26214400,by decide,by decide⟩ : ℚ) (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1877_0_0v (by simp) n1877_0_0t2
private theorem n1877_0_0j3 : SpanFeatureComponent (atomOwner ⟨1877,by decide⟩) 123 (⟨16122693,26214400,by decide,by decide⟩ : ℚ) (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1877_0_0v (by simp) n1877_0_0t3
private theorem n1877_0_0j5 : SpanFeatureComponent (atomOwner ⟨1877,by decide⟩) 123 (⟨16122693,26214400,by decide,by decide⟩ : ℚ) (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1877_0_0v (by simp) n1877_0_0t5
private theorem n1877_0_0j6 : SpanFeatureComponent (atomOwner ⟨1877,by decide⟩) 123 (⟨16122693,26214400,by decide,by decide⟩ : ℚ) (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1877_0_0v (fun _ => activeSpan123) n1877_0_0t6
private theorem n1877_0_0j7 : SpanFeatureComponent (atomOwner ⟨1877,by decide⟩) 123 (⟨16122693,26214400,by decide,by decide⟩ : ℚ) (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1877_0_0v (by simp) n1877_0_0t7
private theorem n1877_0_0j8 : SpanFeatureComponent (atomOwner ⟨1877,by decide⟩) 123 (⟨16122693,26214400,by decide,by decide⟩ : ℚ) (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1877_0_0v (by simp) n1877_0_0t8
private theorem n1877_0_0j9 : SpanFeatureComponent (atomOwner ⟨1877,by decide⟩) 123 (⟨16122693,26214400,by decide,by decide⟩ : ℚ) (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1877_0_0v (by simp) n1877_0_0t9
private theorem n1877_0_0j4 : SpanFeatureComponent (atomOwner ⟨1877,by decide⟩) 123 (⟨16122693,26214400,by decide,by decide⟩ : ℚ) (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1877_valid endpointValue1878_valid endpointPass1877_4
private theorem n1877_0_0j10 : SpanFeatureComponent (atomOwner ⟨1877,by decide⟩) 123 (⟨16122693,26214400,by decide,by decide⟩ : ℚ) (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1877_valid endpointValue1878_valid endpointPass1877_10
theorem atomReplay1877 : Numerics.SpanFeatureBounds (atomOwner ⟨1877,by decide⟩) (atomSpan ⟨1877,by decide⟩) (atomLeft ⟨1877,by decide⟩) (atomRight ⟨1877,by decide⟩) := by
  have hs : atomSpan ⟨1877,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1877,by decide⟩ = (⟨16122693,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1877,by decide⟩ = (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1877_0_0j0
  · exact n1877_0_0j1
  · exact n1877_0_0j2
  · exact n1877_0_0j3
  · exact n1877_0_0j4
  · exact n1877_0_0j5
  · exact n1877_0_0j6
  · exact n1877_0_0j7
  · exact n1877_0_0j8
  · exact n1877_0_0j9
  · exact n1877_0_0j10
private theorem n1878_0_0j0 : SpanFeatureComponent (atomOwner ⟨1878,by decide⟩) 123 (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) (⟨54414739,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1878_0_0v (by simp) n1878_0_0t0
private theorem n1878_0_0j1 : SpanFeatureComponent (atomOwner ⟨1878,by decide⟩) 123 (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) (⟨54414739,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1878_0_0v (by simp) n1878_0_0t1
private theorem n1878_0_0j2 : SpanFeatureComponent (atomOwner ⟨1878,by decide⟩) 123 (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) (⟨54414739,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1878_0_0v (by simp) n1878_0_0t2
private theorem n1878_0_0j3 : SpanFeatureComponent (atomOwner ⟨1878,by decide⟩) 123 (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) (⟨54414739,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1878_0_0v (by simp) n1878_0_0t3
private theorem n1878_0_0j5 : SpanFeatureComponent (atomOwner ⟨1878,by decide⟩) 123 (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) (⟨54414739,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1878_0_0v (by simp) n1878_0_0t5
private theorem n1878_0_0j6 : SpanFeatureComponent (atomOwner ⟨1878,by decide⟩) 123 (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) (⟨54414739,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1878_0_0v (fun _ => activeSpan123) n1878_0_0t6
private theorem n1878_0_0j7 : SpanFeatureComponent (atomOwner ⟨1878,by decide⟩) 123 (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) (⟨54414739,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1878_0_0v (by simp) n1878_0_0t7
private theorem n1878_0_0j8 : SpanFeatureComponent (atomOwner ⟨1878,by decide⟩) 123 (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) (⟨54414739,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1878_0_0v (by simp) n1878_0_0t8
private theorem n1878_0_0j9 : SpanFeatureComponent (atomOwner ⟨1878,by decide⟩) 123 (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) (⟨54414739,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1878_0_0v (by simp) n1878_0_0t9
private theorem n1878_0_0j4 : SpanFeatureComponent (atomOwner ⟨1878,by decide⟩) 123 (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) (⟨54414739,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1878_valid endpointValue1879_valid endpointPass1878_4
private theorem n1878_0_0j10 : SpanFeatureComponent (atomOwner ⟨1878,by decide⟩) 123 (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) (⟨54414739,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1878_valid endpointValue1879_valid endpointPass1878_10
theorem atomReplay1878 : Numerics.SpanFeatureBounds (atomOwner ⟨1878,by decide⟩) (atomSpan ⟨1878,by decide⟩) (atomLeft ⟨1878,by decide⟩) (atomRight ⟨1878,by decide⟩) := by
  have hs : atomSpan ⟨1878,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1878,by decide⟩ = (⟨3482521973,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1878,by decide⟩ = (⟨54414739,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1878_0_0j0
  · exact n1878_0_0j1
  · exact n1878_0_0j2
  · exact n1878_0_0j3
  · exact n1878_0_0j4
  · exact n1878_0_0j5
  · exact n1878_0_0j6
  · exact n1878_0_0j7
  · exact n1878_0_0j8
  · exact n1878_0_0j9
  · exact n1878_0_0j10
private theorem n1879_0_0j0 : SpanFeatureComponent (atomOwner ⟨1879,by decide⟩) 123 (⟨54414739,88473600,by decide,by decide⟩ : ℚ) (⟨128983913,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1879_0_0v (by simp) n1879_0_0t0
private theorem n1879_0_0j1 : SpanFeatureComponent (atomOwner ⟨1879,by decide⟩) 123 (⟨54414739,88473600,by decide,by decide⟩ : ℚ) (⟨128983913,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1879_0_0v (by simp) n1879_0_0t1
private theorem n1879_0_0j2 : SpanFeatureComponent (atomOwner ⟨1879,by decide⟩) 123 (⟨54414739,88473600,by decide,by decide⟩ : ℚ) (⟨128983913,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1879_0_0v (by simp) n1879_0_0t2
private theorem n1879_0_0j3 : SpanFeatureComponent (atomOwner ⟨1879,by decide⟩) 123 (⟨54414739,88473600,by decide,by decide⟩ : ℚ) (⟨128983913,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1879_0_0v (by simp) n1879_0_0t3
private theorem n1879_0_0j5 : SpanFeatureComponent (atomOwner ⟨1879,by decide⟩) 123 (⟨54414739,88473600,by decide,by decide⟩ : ℚ) (⟨128983913,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1879_0_0v (by simp) n1879_0_0t5
private theorem n1879_0_0j6 : SpanFeatureComponent (atomOwner ⟨1879,by decide⟩) 123 (⟨54414739,88473600,by decide,by decide⟩ : ℚ) (⟨128983913,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1879_0_0v (fun _ => activeSpan123) n1879_0_0t6
private theorem n1879_0_0j7 : SpanFeatureComponent (atomOwner ⟨1879,by decide⟩) 123 (⟨54414739,88473600,by decide,by decide⟩ : ℚ) (⟨128983913,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1879_0_0v (by simp) n1879_0_0t7
private theorem n1879_0_0j8 : SpanFeatureComponent (atomOwner ⟨1879,by decide⟩) 123 (⟨54414739,88473600,by decide,by decide⟩ : ℚ) (⟨128983913,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1879_0_0v (by simp) n1879_0_0t8
private theorem n1879_0_0j9 : SpanFeatureComponent (atomOwner ⟨1879,by decide⟩) 123 (⟨54414739,88473600,by decide,by decide⟩ : ℚ) (⟨128983913,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1879_0_0v (by simp) n1879_0_0t9
private theorem n1879_0_0j4 : SpanFeatureComponent (atomOwner ⟨1879,by decide⟩) 123 (⟨54414739,88473600,by decide,by decide⟩ : ℚ) (⟨128983913,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1879_valid endpointValue1880_valid endpointPass1879_4
private theorem n1879_0_0j10 : SpanFeatureComponent (atomOwner ⟨1879,by decide⟩) 123 (⟨54414739,88473600,by decide,by decide⟩ : ℚ) (⟨128983913,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1879_valid endpointValue1880_valid endpointPass1879_10
theorem atomReplay1879 : Numerics.SpanFeatureBounds (atomOwner ⟨1879,by decide⟩) (atomSpan ⟨1879,by decide⟩) (atomLeft ⟨1879,by decide⟩) (atomRight ⟨1879,by decide⟩) := by
  have hs : atomSpan ⟨1879,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1879,by decide⟩ = (⟨54414739,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1879,by decide⟩ = (⟨128983913,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1879_0_0j0
  · exact n1879_0_0j1
  · exact n1879_0_0j2
  · exact n1879_0_0j3
  · exact n1879_0_0j4
  · exact n1879_0_0j5
  · exact n1879_0_0j6
  · exact n1879_0_0j7
  · exact n1879_0_0j8
  · exact n1879_0_0j9
  · exact n1879_0_0j10
private theorem n1880_0_0j0 : SpanFeatureComponent (atomOwner ⟨1880,by decide⟩) 123 (⟨128983913,209715200,by decide,by decide⟩ : ℚ) (⟨435323629,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1880_0_0v (by simp) n1880_0_0t0
private theorem n1880_0_0j1 : SpanFeatureComponent (atomOwner ⟨1880,by decide⟩) 123 (⟨128983913,209715200,by decide,by decide⟩ : ℚ) (⟨435323629,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1880_0_0v (by simp) n1880_0_0t1
private theorem n1880_0_0j2 : SpanFeatureComponent (atomOwner ⟨1880,by decide⟩) 123 (⟨128983913,209715200,by decide,by decide⟩ : ℚ) (⟨435323629,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1880_0_0v (by simp) n1880_0_0t2
private theorem n1880_0_0j3 : SpanFeatureComponent (atomOwner ⟨1880,by decide⟩) 123 (⟨128983913,209715200,by decide,by decide⟩ : ℚ) (⟨435323629,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1880_0_0v (by simp) n1880_0_0t3
private theorem n1880_0_0j5 : SpanFeatureComponent (atomOwner ⟨1880,by decide⟩) 123 (⟨128983913,209715200,by decide,by decide⟩ : ℚ) (⟨435323629,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1880_0_0v (by simp) n1880_0_0t5
private theorem n1880_0_0j6 : SpanFeatureComponent (atomOwner ⟨1880,by decide⟩) 123 (⟨128983913,209715200,by decide,by decide⟩ : ℚ) (⟨435323629,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1880_0_0v (fun _ => activeSpan123) n1880_0_0t6
private theorem n1880_0_0j7 : SpanFeatureComponent (atomOwner ⟨1880,by decide⟩) 123 (⟨128983913,209715200,by decide,by decide⟩ : ℚ) (⟨435323629,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1880_0_0v (by simp) n1880_0_0t7
private theorem n1880_0_0j8 : SpanFeatureComponent (atomOwner ⟨1880,by decide⟩) 123 (⟨128983913,209715200,by decide,by decide⟩ : ℚ) (⟨435323629,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1880_0_0v (by simp) n1880_0_0t8
private theorem n1880_0_0j9 : SpanFeatureComponent (atomOwner ⟨1880,by decide⟩) 123 (⟨128983913,209715200,by decide,by decide⟩ : ℚ) (⟨435323629,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1880_0_0v (by simp) n1880_0_0t9
private theorem n1880_0_0j4 : SpanFeatureComponent (atomOwner ⟨1880,by decide⟩) 123 (⟨128983913,209715200,by decide,by decide⟩ : ℚ) (⟨435323629,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1880_valid endpointValue1881_valid endpointPass1880_4
private theorem n1880_0_0j10 : SpanFeatureComponent (atomOwner ⟨1880,by decide⟩) 123 (⟨128983913,209715200,by decide,by decide⟩ : ℚ) (⟨435323629,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1880_valid endpointValue1881_valid endpointPass1880_10
theorem atomReplay1880 : Numerics.SpanFeatureBounds (atomOwner ⟨1880,by decide⟩) (atomSpan ⟨1880,by decide⟩) (atomLeft ⟨1880,by decide⟩) (atomRight ⟨1880,by decide⟩) := by
  have hs : atomSpan ⟨1880,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1880,by decide⟩ = (⟨128983913,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1880,by decide⟩ = (⟨435323629,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1880_0_0j0
  · exact n1880_0_0j1
  · exact n1880_0_0j2
  · exact n1880_0_0j3
  · exact n1880_0_0j4
  · exact n1880_0_0j5
  · exact n1880_0_0j6
  · exact n1880_0_0j7
  · exact n1880_0_0j8
  · exact n1880_0_0j9
  · exact n1880_0_0j10
private theorem n1881_0_0j0 : SpanFeatureComponent (atomOwner ⟨1881,by decide⟩) 123 (⟨435323629,707788800,by decide,by decide⟩ : ℚ) (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1881_0_0v (by simp) n1881_0_0t0
private theorem n1881_0_0j1 : SpanFeatureComponent (atomOwner ⟨1881,by decide⟩) 123 (⟨435323629,707788800,by decide,by decide⟩ : ℚ) (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1881_0_0v (by simp) n1881_0_0t1
private theorem n1881_0_0j2 : SpanFeatureComponent (atomOwner ⟨1881,by decide⟩) 123 (⟨435323629,707788800,by decide,by decide⟩ : ℚ) (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1881_0_0v (by simp) n1881_0_0t2
private theorem n1881_0_0j3 : SpanFeatureComponent (atomOwner ⟨1881,by decide⟩) 123 (⟨435323629,707788800,by decide,by decide⟩ : ℚ) (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1881_0_0v (by simp) n1881_0_0t3
private theorem n1881_0_0j5 : SpanFeatureComponent (atomOwner ⟨1881,by decide⟩) 123 (⟨435323629,707788800,by decide,by decide⟩ : ℚ) (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1881_0_0v (by simp) n1881_0_0t5
private theorem n1881_0_0j6 : SpanFeatureComponent (atomOwner ⟨1881,by decide⟩) 123 (⟨435323629,707788800,by decide,by decide⟩ : ℚ) (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1881_0_0v (fun _ => activeSpan123) n1881_0_0t6
private theorem n1881_0_0j7 : SpanFeatureComponent (atomOwner ⟨1881,by decide⟩) 123 (⟨435323629,707788800,by decide,by decide⟩ : ℚ) (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1881_0_0v (by simp) n1881_0_0t7
private theorem n1881_0_0j8 : SpanFeatureComponent (atomOwner ⟨1881,by decide⟩) 123 (⟨435323629,707788800,by decide,by decide⟩ : ℚ) (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1881_0_0v (by simp) n1881_0_0t8
private theorem n1881_0_0j9 : SpanFeatureComponent (atomOwner ⟨1881,by decide⟩) 123 (⟨435323629,707788800,by decide,by decide⟩ : ℚ) (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1881_0_0v (by simp) n1881_0_0t9
private theorem n1881_0_0j4 : SpanFeatureComponent (atomOwner ⟨1881,by decide⟩) 123 (⟨435323629,707788800,by decide,by decide⟩ : ℚ) (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1881_valid endpointValue1882_valid endpointPass1881_4
private theorem n1881_0_0j10 : SpanFeatureComponent (atomOwner ⟨1881,by decide⟩) 123 (⟨435323629,707788800,by decide,by decide⟩ : ℚ) (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1881_valid endpointValue1882_valid endpointPass1881_10
theorem atomReplay1881 : Numerics.SpanFeatureBounds (atomOwner ⟨1881,by decide⟩) (atomSpan ⟨1881,by decide⟩) (atomLeft ⟨1881,by decide⟩) (atomRight ⟨1881,by decide⟩) := by
  have hs : atomSpan ⟨1881,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1881,by decide⟩ = (⟨435323629,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1881,by decide⟩ = (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1881_0_0j0
  · exact n1881_0_0j1
  · exact n1881_0_0j2
  · exact n1881_0_0j3
  · exact n1881_0_0j4
  · exact n1881_0_0j5
  · exact n1881_0_0j6
  · exact n1881_0_0j7
  · exact n1881_0_0j8
  · exact n1881_0_0j9
  · exact n1881_0_0j10
private theorem n1882_0_0j0 : SpanFeatureComponent (atomOwner ⟨1882,by decide⟩) 123 (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) (⟨251927,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1882_0_0v (by simp) n1882_0_0t0
private theorem n1882_0_0j1 : SpanFeatureComponent (atomOwner ⟨1882,by decide⟩) 123 (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) (⟨251927,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1882_0_0v (by simp) n1882_0_0t1
private theorem n1882_0_0j2 : SpanFeatureComponent (atomOwner ⟨1882,by decide⟩) 123 (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) (⟨251927,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1882_0_0v (by simp) n1882_0_0t2
private theorem n1882_0_0j3 : SpanFeatureComponent (atomOwner ⟨1882,by decide⟩) 123 (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) (⟨251927,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1882_0_0v (by simp) n1882_0_0t3
private theorem n1882_0_0j5 : SpanFeatureComponent (atomOwner ⟨1882,by decide⟩) 123 (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) (⟨251927,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1882_0_0v (by simp) n1882_0_0t5
private theorem n1882_0_0j6 : SpanFeatureComponent (atomOwner ⟨1882,by decide⟩) 123 (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) (⟨251927,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1882_0_0v (fun _ => activeSpan123) n1882_0_0t6
private theorem n1882_0_0j7 : SpanFeatureComponent (atomOwner ⟨1882,by decide⟩) 123 (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) (⟨251927,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1882_0_0v (by simp) n1882_0_0t7
private theorem n1882_0_0j8 : SpanFeatureComponent (atomOwner ⟨1882,by decide⟩) 123 (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) (⟨251927,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1882_0_0v (by simp) n1882_0_0t8
private theorem n1882_0_0j9 : SpanFeatureComponent (atomOwner ⟨1882,by decide⟩) 123 (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) (⟨251927,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1882_0_0v (by simp) n1882_0_0t9
private theorem n1882_0_0j4 : SpanFeatureComponent (atomOwner ⟨1882,by decide⟩) 123 (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) (⟨251927,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1882_valid endpointValue1883_valid endpointPass1882_4
private theorem n1882_0_0j10 : SpanFeatureComponent (atomOwner ⟨1882,by decide⟩) 123 (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) (⟨251927,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1882_valid endpointValue1883_valid endpointPass1882_10
theorem atomReplay1882 : Numerics.SpanFeatureBounds (atomOwner ⟨1882,by decide⟩) (atomSpan ⟨1882,by decide⟩) (atomLeft ⟨1882,by decide⟩) (atomRight ⟨1882,by decide⟩) := by
  have hs : atomSpan ⟨1882,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1882,by decide⟩ = (⟨3482613433,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1882,by decide⟩ = (⟨251927,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1882_0_0j0
  · exact n1882_0_0j1
  · exact n1882_0_0j2
  · exact n1882_0_0j3
  · exact n1882_0_0j4
  · exact n1882_0_0j5
  · exact n1882_0_0j6
  · exact n1882_0_0j7
  · exact n1882_0_0j8
  · exact n1882_0_0j9
  · exact n1882_0_0j10
private theorem n1883_0_0j0 : SpanFeatureComponent (atomOwner ⟨1883,by decide⟩) 123 (⟨251927,409600,by decide,by decide⟩ : ℚ) (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1883_0_0v (by simp) n1883_0_0t0
private theorem n1883_0_0j1 : SpanFeatureComponent (atomOwner ⟨1883,by decide⟩) 123 (⟨251927,409600,by decide,by decide⟩ : ℚ) (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1883_0_0v (by simp) n1883_0_0t1
private theorem n1883_0_0j2 : SpanFeatureComponent (atomOwner ⟨1883,by decide⟩) 123 (⟨251927,409600,by decide,by decide⟩ : ℚ) (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1883_0_0v (by simp) n1883_0_0t2
private theorem n1883_0_0j3 : SpanFeatureComponent (atomOwner ⟨1883,by decide⟩) 123 (⟨251927,409600,by decide,by decide⟩ : ℚ) (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1883_0_0v (by simp) n1883_0_0t3
private theorem n1883_0_0j5 : SpanFeatureComponent (atomOwner ⟨1883,by decide⟩) 123 (⟨251927,409600,by decide,by decide⟩ : ℚ) (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1883_0_0v (by simp) n1883_0_0t5
private theorem n1883_0_0j6 : SpanFeatureComponent (atomOwner ⟨1883,by decide⟩) 123 (⟨251927,409600,by decide,by decide⟩ : ℚ) (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1883_0_0v (fun _ => activeSpan123) n1883_0_0t6
private theorem n1883_0_0j7 : SpanFeatureComponent (atomOwner ⟨1883,by decide⟩) 123 (⟨251927,409600,by decide,by decide⟩ : ℚ) (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1883_0_0v (by simp) n1883_0_0t7
private theorem n1883_0_0j8 : SpanFeatureComponent (atomOwner ⟨1883,by decide⟩) 123 (⟨251927,409600,by decide,by decide⟩ : ℚ) (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1883_0_0v (by simp) n1883_0_0t8
private theorem n1883_0_0j9 : SpanFeatureComponent (atomOwner ⟨1883,by decide⟩) 123 (⟨251927,409600,by decide,by decide⟩ : ℚ) (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1883_0_0v (by simp) n1883_0_0t9
private theorem n1883_0_0j4 : SpanFeatureComponent (atomOwner ⟨1883,by decide⟩) 123 (⟨251927,409600,by decide,by decide⟩ : ℚ) (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1883_valid endpointValue1884_valid endpointPass1883_4
private theorem n1883_0_0j10 : SpanFeatureComponent (atomOwner ⟨1883,by decide⟩) 123 (⟨251927,409600,by decide,by decide⟩ : ℚ) (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1883_valid endpointValue1884_valid endpointPass1883_10
theorem atomReplay1883 : Numerics.SpanFeatureBounds (atomOwner ⟨1883,by decide⟩) (atomSpan ⟨1883,by decide⟩) (atomLeft ⟨1883,by decide⟩) (atomRight ⟨1883,by decide⟩) := by
  have hs : atomSpan ⟨1883,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1883,by decide⟩ = (⟨251927,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1883,by decide⟩ = (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1883_0_0j0
  · exact n1883_0_0j1
  · exact n1883_0_0j2
  · exact n1883_0_0j3
  · exact n1883_0_0j4
  · exact n1883_0_0j5
  · exact n1883_0_0j6
  · exact n1883_0_0j7
  · exact n1883_0_0j8
  · exact n1883_0_0j9
  · exact n1883_0_0j10
private theorem n1884_0_0j0 : SpanFeatureComponent (atomOwner ⟨1884,by decide⟩) 123 (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) (⟨435336587,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1884_0_0v (by simp) n1884_0_0t0
private theorem n1884_0_0j1 : SpanFeatureComponent (atomOwner ⟨1884,by decide⟩) 123 (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) (⟨435336587,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1884_0_0v (by simp) n1884_0_0t1
private theorem n1884_0_0j2 : SpanFeatureComponent (atomOwner ⟨1884,by decide⟩) 123 (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) (⟨435336587,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1884_0_0v (by simp) n1884_0_0t2
private theorem n1884_0_0j3 : SpanFeatureComponent (atomOwner ⟨1884,by decide⟩) 123 (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) (⟨435336587,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1884_0_0v (by simp) n1884_0_0t3
private theorem n1884_0_0j5 : SpanFeatureComponent (atomOwner ⟨1884,by decide⟩) 123 (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) (⟨435336587,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1884_0_0v (by simp) n1884_0_0t5
private theorem n1884_0_0j6 : SpanFeatureComponent (atomOwner ⟨1884,by decide⟩) 123 (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) (⟨435336587,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1884_0_0v (fun _ => activeSpan123) n1884_0_0t6
private theorem n1884_0_0j7 : SpanFeatureComponent (atomOwner ⟨1884,by decide⟩) 123 (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) (⟨435336587,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1884_0_0v (by simp) n1884_0_0t7
private theorem n1884_0_0j8 : SpanFeatureComponent (atomOwner ⟨1884,by decide⟩) 123 (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) (⟨435336587,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1884_0_0v (by simp) n1884_0_0t8
private theorem n1884_0_0j9 : SpanFeatureComponent (atomOwner ⟨1884,by decide⟩) 123 (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) (⟨435336587,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1884_0_0v (by simp) n1884_0_0t9
private theorem n1884_0_0j4 : SpanFeatureComponent (atomOwner ⟨1884,by decide⟩) 123 (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) (⟨435336587,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1884_valid endpointValue1885_valid endpointPass1884_4
private theorem n1884_0_0j10 : SpanFeatureComponent (atomOwner ⟨1884,by decide⟩) 123 (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) (⟨435336587,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1884_valid endpointValue1885_valid endpointPass1884_10
theorem atomReplay1884 : Numerics.SpanFeatureBounds (atomOwner ⟨1884,by decide⟩) (atomSpan ⟨1884,by decide⟩) (atomLeft ⟨1884,by decide⟩) (atomRight ⟨1884,by decide⟩) := by
  have hs : atomSpan ⟨1884,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1884,by decide⟩ = (⟨3482665271,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1884,by decide⟩ = (⟨435336587,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1884_0_0j0
  · exact n1884_0_0j1
  · exact n1884_0_0j2
  · exact n1884_0_0j3
  · exact n1884_0_0j4
  · exact n1884_0_0j5
  · exact n1884_0_0j6
  · exact n1884_0_0j7
  · exact n1884_0_0j8
  · exact n1884_0_0j9
  · exact n1884_0_0j10
private theorem n1885_0_0j0 : SpanFeatureComponent (atomOwner ⟨1885,by decide⟩) 123 (⟨435336587,707788800,by decide,by decide⟩ : ℚ) (⟨128989671,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1885_0_0v (by simp) n1885_0_0t0
private theorem n1885_0_0j1 : SpanFeatureComponent (atomOwner ⟨1885,by decide⟩) 123 (⟨435336587,707788800,by decide,by decide⟩ : ℚ) (⟨128989671,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1885_0_0v (by simp) n1885_0_0t1
private theorem n1885_0_0j2 : SpanFeatureComponent (atomOwner ⟨1885,by decide⟩) 123 (⟨435336587,707788800,by decide,by decide⟩ : ℚ) (⟨128989671,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1885_0_0v (by simp) n1885_0_0t2
private theorem n1885_0_0j3 : SpanFeatureComponent (atomOwner ⟨1885,by decide⟩) 123 (⟨435336587,707788800,by decide,by decide⟩ : ℚ) (⟨128989671,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1885_0_0v (by simp) n1885_0_0t3
private theorem n1885_0_0j5 : SpanFeatureComponent (atomOwner ⟨1885,by decide⟩) 123 (⟨435336587,707788800,by decide,by decide⟩ : ℚ) (⟨128989671,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1885_0_0v (by simp) n1885_0_0t5
private theorem n1885_0_0j6 : SpanFeatureComponent (atomOwner ⟨1885,by decide⟩) 123 (⟨435336587,707788800,by decide,by decide⟩ : ℚ) (⟨128989671,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1885_0_0v (fun _ => activeSpan123) n1885_0_0t6
private theorem n1885_0_0j7 : SpanFeatureComponent (atomOwner ⟨1885,by decide⟩) 123 (⟨435336587,707788800,by decide,by decide⟩ : ℚ) (⟨128989671,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1885_0_0v (by simp) n1885_0_0t7
private theorem n1885_0_0j8 : SpanFeatureComponent (atomOwner ⟨1885,by decide⟩) 123 (⟨435336587,707788800,by decide,by decide⟩ : ℚ) (⟨128989671,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1885_0_0v (by simp) n1885_0_0t8
private theorem n1885_0_0j9 : SpanFeatureComponent (atomOwner ⟨1885,by decide⟩) 123 (⟨435336587,707788800,by decide,by decide⟩ : ℚ) (⟨128989671,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1885_0_0v (by simp) n1885_0_0t9
private theorem n1885_0_0j4 : SpanFeatureComponent (atomOwner ⟨1885,by decide⟩) 123 (⟨435336587,707788800,by decide,by decide⟩ : ℚ) (⟨128989671,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1885_valid endpointValue1886_valid endpointPass1885_4
private theorem n1885_0_0j10 : SpanFeatureComponent (atomOwner ⟨1885,by decide⟩) 123 (⟨435336587,707788800,by decide,by decide⟩ : ℚ) (⟨128989671,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1885_valid endpointValue1886_valid endpointPass1885_10
theorem atomReplay1885 : Numerics.SpanFeatureBounds (atomOwner ⟨1885,by decide⟩) (atomSpan ⟨1885,by decide⟩) (atomLeft ⟨1885,by decide⟩) (atomRight ⟨1885,by decide⟩) := by
  have hs : atomSpan ⟨1885,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1885,by decide⟩ = (⟨435336587,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1885,by decide⟩ = (⟨128989671,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1885_0_0j0
  · exact n1885_0_0j1
  · exact n1885_0_0j2
  · exact n1885_0_0j3
  · exact n1885_0_0j4
  · exact n1885_0_0j5
  · exact n1885_0_0j6
  · exact n1885_0_0j7
  · exact n1885_0_0j8
  · exact n1885_0_0j9
  · exact n1885_0_0j10
private theorem n1886_0_0j0 : SpanFeatureComponent (atomOwner ⟨1886,by decide⟩) 123 (⟨128989671,209715200,by decide,by decide⟩ : ℚ) (⟨54417977,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1886_0_0v (by simp) n1886_0_0t0
private theorem n1886_0_0j1 : SpanFeatureComponent (atomOwner ⟨1886,by decide⟩) 123 (⟨128989671,209715200,by decide,by decide⟩ : ℚ) (⟨54417977,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1886_0_0v (by simp) n1886_0_0t1
private theorem n1886_0_0j2 : SpanFeatureComponent (atomOwner ⟨1886,by decide⟩) 123 (⟨128989671,209715200,by decide,by decide⟩ : ℚ) (⟨54417977,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1886_0_0v (by simp) n1886_0_0t2
private theorem n1886_0_0j3 : SpanFeatureComponent (atomOwner ⟨1886,by decide⟩) 123 (⟨128989671,209715200,by decide,by decide⟩ : ℚ) (⟨54417977,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1886_0_0v (by simp) n1886_0_0t3
private theorem n1886_0_0j5 : SpanFeatureComponent (atomOwner ⟨1886,by decide⟩) 123 (⟨128989671,209715200,by decide,by decide⟩ : ℚ) (⟨54417977,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1886_0_0v (by simp) n1886_0_0t5
private theorem n1886_0_0j6 : SpanFeatureComponent (atomOwner ⟨1886,by decide⟩) 123 (⟨128989671,209715200,by decide,by decide⟩ : ℚ) (⟨54417977,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1886_0_0v (fun _ => activeSpan123) n1886_0_0t6
private theorem n1886_0_0j7 : SpanFeatureComponent (atomOwner ⟨1886,by decide⟩) 123 (⟨128989671,209715200,by decide,by decide⟩ : ℚ) (⟨54417977,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1886_0_0v (by simp) n1886_0_0t7
private theorem n1886_0_0j8 : SpanFeatureComponent (atomOwner ⟨1886,by decide⟩) 123 (⟨128989671,209715200,by decide,by decide⟩ : ℚ) (⟨54417977,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1886_0_0v (by simp) n1886_0_0t8
private theorem n1886_0_0j9 : SpanFeatureComponent (atomOwner ⟨1886,by decide⟩) 123 (⟨128989671,209715200,by decide,by decide⟩ : ℚ) (⟨54417977,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1886_0_0v (by simp) n1886_0_0t9
private theorem n1886_0_0j4 : SpanFeatureComponent (atomOwner ⟨1886,by decide⟩) 123 (⟨128989671,209715200,by decide,by decide⟩ : ℚ) (⟨54417977,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1886_valid endpointValue1887_valid endpointPass1886_4
private theorem n1886_0_0j10 : SpanFeatureComponent (atomOwner ⟨1886,by decide⟩) 123 (⟨128989671,209715200,by decide,by decide⟩ : ℚ) (⟨54417977,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1886_valid endpointValue1887_valid endpointPass1886_10
theorem atomReplay1886 : Numerics.SpanFeatureBounds (atomOwner ⟨1886,by decide⟩) (atomSpan ⟨1886,by decide⟩) (atomLeft ⟨1886,by decide⟩) (atomRight ⟨1886,by decide⟩) := by
  have hs : atomSpan ⟨1886,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1886,by decide⟩ = (⟨128989671,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1886,by decide⟩ = (⟨54417977,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1886_0_0j0
  · exact n1886_0_0j1
  · exact n1886_0_0j2
  · exact n1886_0_0j3
  · exact n1886_0_0j4
  · exact n1886_0_0j5
  · exact n1886_0_0j6
  · exact n1886_0_0j7
  · exact n1886_0_0j8
  · exact n1886_0_0j9
  · exact n1886_0_0j10
private theorem n1887_0_0j0 : SpanFeatureComponent (atomOwner ⟨1887,by decide⟩) 123 (⟨54417977,88473600,by decide,by decide⟩ : ℚ) (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1887_0_0v (by simp) n1887_0_0t0
private theorem n1887_0_0j1 : SpanFeatureComponent (atomOwner ⟨1887,by decide⟩) 123 (⟨54417977,88473600,by decide,by decide⟩ : ℚ) (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1887_0_0v (by simp) n1887_0_0t1
private theorem n1887_0_0j2 : SpanFeatureComponent (atomOwner ⟨1887,by decide⟩) 123 (⟨54417977,88473600,by decide,by decide⟩ : ℚ) (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1887_0_0v (by simp) n1887_0_0t2
private theorem n1887_0_0j3 : SpanFeatureComponent (atomOwner ⟨1887,by decide⟩) 123 (⟨54417977,88473600,by decide,by decide⟩ : ℚ) (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1887_0_0v (by simp) n1887_0_0t3
private theorem n1887_0_0j5 : SpanFeatureComponent (atomOwner ⟨1887,by decide⟩) 123 (⟨54417977,88473600,by decide,by decide⟩ : ℚ) (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1887_0_0v (by simp) n1887_0_0t5
private theorem n1887_0_0j6 : SpanFeatureComponent (atomOwner ⟨1887,by decide⟩) 123 (⟨54417977,88473600,by decide,by decide⟩ : ℚ) (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1887_0_0v (fun _ => activeSpan123) n1887_0_0t6
private theorem n1887_0_0j7 : SpanFeatureComponent (atomOwner ⟨1887,by decide⟩) 123 (⟨54417977,88473600,by decide,by decide⟩ : ℚ) (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1887_0_0v (by simp) n1887_0_0t7
private theorem n1887_0_0j8 : SpanFeatureComponent (atomOwner ⟨1887,by decide⟩) 123 (⟨54417977,88473600,by decide,by decide⟩ : ℚ) (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1887_0_0v (by simp) n1887_0_0t8
private theorem n1887_0_0j9 : SpanFeatureComponent (atomOwner ⟨1887,by decide⟩) 123 (⟨54417977,88473600,by decide,by decide⟩ : ℚ) (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1887_0_0v (by simp) n1887_0_0t9
private theorem n1887_0_0j4 : SpanFeatureComponent (atomOwner ⟨1887,by decide⟩) 123 (⟨54417977,88473600,by decide,by decide⟩ : ℚ) (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1887_valid endpointValue1888_valid endpointPass1887_4
private theorem n1887_0_0j10 : SpanFeatureComponent (atomOwner ⟨1887,by decide⟩) 123 (⟨54417977,88473600,by decide,by decide⟩ : ℚ) (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1887_valid endpointValue1888_valid endpointPass1887_10
theorem atomReplay1887 : Numerics.SpanFeatureBounds (atomOwner ⟨1887,by decide⟩) (atomSpan ⟨1887,by decide⟩) (atomLeft ⟨1887,by decide⟩) (atomRight ⟨1887,by decide⟩) := by
  have hs : atomSpan ⟨1887,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1887,by decide⟩ = (⟨54417977,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1887,by decide⟩ = (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1887_0_0j0
  · exact n1887_0_0j1
  · exact n1887_0_0j2
  · exact n1887_0_0j3
  · exact n1887_0_0j4
  · exact n1887_0_0j5
  · exact n1887_0_0j6
  · exact n1887_0_0j7
  · exact n1887_0_0j8
  · exact n1887_0_0j9
  · exact n1887_0_0j10

theorem replayPart58 : CoversIndices AtomReplayed 1856 1888 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1856 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1856
  · intro h
    exact atomReplay1857
  · intro h
    exact atomReplay1858
  · intro h
    exact atomReplay1859
  · intro h
    exact atomReplay1860
  · intro h
    exact atomReplay1861
  · intro h
    exact atomReplay1862
  · intro h
    exact atomReplay1863
  · intro h
    exact atomReplay1864
  · intro h
    exact atomReplay1865
  · intro h
    exact atomReplay1866
  · intro h
    exact atomReplay1867
  · intro h
    exact atomReplay1868
  · intro h
    exact atomReplay1869
  · intro h
    exact atomReplay1870
  · intro h
    exact atomReplay1871
  · intro h
    exact atomReplay1872
  · intro h
    exact atomReplay1873
  · intro h
    exact atomReplay1874
  · intro h
    exact atomReplay1875
  · intro h
    exact atomReplay1876
  · intro h
    exact atomReplay1877
  · intro h
    exact atomReplay1878
  · intro h
    exact atomReplay1879
  · intro h
    exact atomReplay1880
  · intro h
    exact atomReplay1881
  · intro h
    exact atomReplay1882
  · intro h
    exact atomReplay1883
  · intro h
    exact atomReplay1884
  · intro h
    exact atomReplay1885
  · intro h
    exact atomReplay1886
  · intro h
    exact atomReplay1887
end Frankl.CertificateFeature
