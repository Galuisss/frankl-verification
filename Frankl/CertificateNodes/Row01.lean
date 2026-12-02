import Frankl.CertificateNodeData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_01_00 :
    Real.log 2 * nodeT 1 * nodeT 0 ≤
      Real.binEntropy (nodeX 1 * nodeX 0 + nodeF 1 * nodeF 0) := by
  have h : 0 ≤ nodeX 1 * nodeX 0 + nodeF 1 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 1 * nodeX 0 + nodeF 1 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_01_01 :
    Real.log 2 * nodeT 1 * nodeT 1 ≤
      Real.binEntropy (nodeX 1 * nodeX 1 + nodeF 1 * nodeF 1) := by
  have hp : Real.log ((1/800 : ℚ) : ℝ) ≤ ((-417788232979/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 10)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((799/800 : ℚ) : ℝ) ≤ ((-625390949/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/800 : ℚ)) (a := (-417788232979/62500000000 : ℚ))
      (b := (-625390949/500000000000 : ℚ)) (t := (866066041/62500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_01 (j : ℕ) (hj : j ≤ 1) :
    Real.log 2 * nodeT 1 * nodeT j ≤
      Real.binEntropy (nodeX 1 * nodeX j + nodeF 1 * nodeF j) := by
  interval_cases j
  · exact pair_01_00
  · exact pair_01_01

end Frankl.Certificate
