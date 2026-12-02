import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 100000
namespace Frankl.Certificate

/-- Rational moment-cell endpoints, scaled by `10⁷`. -/
def momentEdges : List ℕ :=
  [1281250, 1531920, 1782589, 2033259, 2283929, 2534598, 2785268, 3035938, 3286607, 3537277, 3787946, 4038616, 4289286, 4539955, 4790625, 5041295, 5291964, 5542634, 5793304, 6043973, 6294643, 6545312, 6795982, 7046652, 7297321, 7547991, 7798661, 8049330, 8300000, 8311597, 8323194, 8334792, 8346389, 8357986, 8369583, 8381181, 8392778, 8404375, 8415972, 8427569, 8439167, 8450764, 8462361, 8473958, 8485556, 8497153, 8508750, 8520347, 8531944, 8543542, 8555139, 8566736, 8578333, 8589931, 8601528, 8613125, 8624722, 8636319, 8647917, 8659514, 8671111, 8682708, 8694306, 8705903, 8717500, 8729097, 8740694, 8752292, 8763889, 8775486, 8787083, 8798681, 8810278, 8821875, 8833472, 8845069, 8856667, 8868264, 8879861, 8891458, 8903056, 8914653, 8926250, 8937847, 8949444, 8961042, 8972639, 8984236, 8995833, 9007431, 9019028, 9030625, 9042222, 9053819, 9065417, 9077014, 9088611, 9100208, 9111806, 9123403, 9135000, 9146597, 9158194, 9169792, 9181389, 9192986, 9204583, 9216181, 9227778, 9239375, 9250972, 9262569, 9274167, 9285764, 9297361, 9308958, 9320556, 9332153, 9343750, 9355347, 9366944, 9378542, 9390139, 9401736, 9413333, 9424931, 9436528, 9448125, 9459722, 9471319, 9482917, 9494514, 9506111, 9517708, 9529306, 9540903, 9552500, 9564097, 9575694, 9587292, 9598889, 9610486, 9622083, 9633681, 9645278, 9656875, 9668472, 9680069, 9691667, 9703264, 9714861, 9726458, 9738056, 9749653, 9761250, 9772847, 9784444, 9796042, 9807639, 9819236, 9830833, 9842431, 9854028, 9865625, 9877222, 9888819, 9900417, 9912014, 9923611, 9935208, 9946806, 9958403, 9970000, 10000000]

noncomputable def momentEdge (i : ℕ) : ℝ := (momentEdges[i]! : ℝ)/10^7

theorem momentEdges_length : momentEdges.length = 174 := by decide

theorem consecutive_closed_cells_cover (f : ℕ → ℝ) (n : ℕ) {t : ℝ}
    (hlo : f 0 ≤ t) (hhi : t ≤ f (n+1)) :
    ∃ i ≤ n, f i ≤ t ∧ t ≤ f (i+1) := by
  induction n with
  | zero => exact ⟨0, by omega, hlo, hhi⟩
  | succ n ih =>
      by_cases ht : t ≤ f (n+1)
      · obtain ⟨i, hi, hil, hih⟩ := ih ht
        exact ⟨i, by omega, hil, hih⟩
      · exact ⟨n+1, by omega, le_of_lt (lt_of_not_ge ht), hhi⟩

/-- The 173 manuscript cells cover the full permitted moment range. -/
theorem momentCells_cover {t : ℝ} (ht : 41/320 ≤ t) (ht1 : t ≤ 1) :
    ∃ i : Fin 173, momentEdge i ≤ t ∧ t ≤ momentEdge (i+1) := by
  have hlo : momentEdge 0 ≤ t := by
    norm_num [momentEdge, momentEdges]
    exact ht
  have hhi : t ≤ momentEdge 173 := by
    norm_num [momentEdge, momentEdges]
    exact ht1
  obtain ⟨i, hi, hil, hih⟩ := consecutive_closed_cells_cover momentEdge 172 hlo hhi
  exact ⟨⟨i, by omega⟩, hil, hih⟩

end Frankl.Certificate
