import Frankl.Interpolation
import Frankl.CertificateNodes
import Frankl.EntropyCoupling

namespace Frankl
open FiniteLaw Certificate

private theorem table_segment {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ j < 58, ∃ v ∈ Set.Icc (0:ℝ) 1, x = blend v (nodeX j) (nodeX (j+1)) := by
  apply exists_blend_nodes _ (by decide)
  · simpa [nodeX, nodeData] using hx.1
  · simpa [nodeX, nodeData] using hx.2

/-- A law supported on the two adjacent nodes whose barycentre is x. -/
noncomputable def tableRounding (x : ℝ) : FiniteLaw (Fin 59) := by
  classical
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1
  · let j := (table_segment hx).choose
    have hj : j < 58 := (table_segment hx).choose_spec.1
    let H := (table_segment hx).choose_spec.2
    exact (twoNodeLaw H.choose_spec.1).map fun i =>
      if i then ⟨j+1, by omega⟩ else ⟨j, by omega⟩
  · exact uniform _

theorem tableRounding_mean {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (tableRounding x).mean (fun i => nodeX i) = x := by
  unfold tableRounding
  simp only [dite_eq_left hx]
  change (∑ i, _ * nodeX _) = _
  rw [sum_map]
  apply (mean_twoNode _ _).trans
  exact (table_segment hx).choose_spec.2.choose_spec.2.symm

noncomputable def tableResponse (x : ℝ) := (tableRounding x).mean (fun i => nodeF i)
noncomputable def tableAmplitude (x : ℝ) := (tableRounding x).mean (fun i => nodeT i)

theorem tableResponse_admissible : AdmissibleResponse tableResponse := by
  intro x hx
  have H := response_mean (tableRounding x) (X := fun i => nodeX i) (f := fun i => nodeF i)
    (fun i => node_admissible i i.isLt)
  rw [tableRounding_mean hx] at H
  exact ⟨H.1, le_min H.2.1 H.2.2⟩

theorem tableResponse_minorant {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    Real.log 2 * tableAmplitude x * tableAmplitude y ≤
      Real.binEntropy (x*y + tableResponse x*tableResponse y) := by
  have H := interpolate_response (tableRounding x) (tableRounding y)
    (fun i => nodeX i) (fun i => nodeF i) (fun i => nodeT i)
    (fun i => node_admissible i i.isLt) (fun i j => node_entropy i j i.isLt j.isLt)
  simpa only [tableRounding_mean hx, tableRounding_mean hy, tableAmplitude, tableResponse] using H

/-- The table amplitude at any input is the linear interpolant on a bracketing segment. -/
theorem tableAmplitude_segment {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ j < 58, ∃ v ∈ Set.Icc (0:ℝ) 1,
      x = blend v (nodeX j) (nodeX (j+1)) ∧ tableAmplitude x = blend v (nodeT j) (nodeT (j+1)) := by
  let H := (table_segment hx).choose_spec
  refine ⟨(table_segment hx).choose,H.1,H.2.choose,H.2.choose_spec.1,H.2.choose_spec.2,?_⟩
  unfold tableAmplitude tableRounding
  simp only [dite_eq_left hx]
  change (∑ i, _ * nodeT _) = _
  rw [sum_map]
  exact mean_twoNode _ _

end Frankl
