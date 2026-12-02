import Frankl.CertificateNodes.Row00

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_02_00 :
    Real.log 2 * nodeT 2 * nodeT 0 ≤
      Real.binEntropy (nodeX 2 * nodeX 0 + nodeF 2 * nodeF 0) := by
  have h : 0 ≤ nodeX 2 * nodeX 0 + nodeF 2 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 2 * nodeX 0 + nodeF 2 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_02_01 :
    Real.log 2 * nodeT 2 * nodeT 1 ≤
      Real.binEntropy (nodeX 2 * nodeX 1 + nodeF 2 * nodeF 1) := by
  have hp : Real.log ((1/400 : ℚ) : ℝ) ≤ ((-187233267097/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 9)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((399/400 : ℚ) : ℝ) ≤ ((-500626043/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/400 : ℚ)) (a := (-187233267097/31250000000 : ℚ))
      (b := (-500626043/200000000000 : ℚ)) (t := (489963421/19531250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_02_02 :
    Real.log 2 * nodeT 2 * nodeT 2 ≤
      Real.binEntropy (nodeX 2 * nodeX 2 + nodeF 2 * nodeF 2) := by
  have hp : Real.log ((1/200 : ℚ) : ℝ) ≤ ((-1059663473309/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 8)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((199/200 : ℚ) : ℝ) ≤ ((-250627091/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/200 : ℚ)) (a := (-1059663473309/200000000000 : ℚ))
      (b := (-250627091/50000000000 : ℚ)) (t := (277189201/6103515625 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_02 (j : ℕ) (hj : j ≤ 2) :
    Real.log 2 * nodeT 2 * nodeT j ≤
      Real.binEntropy (nodeX 2 * nodeX j + nodeF 2 * nodeF j) := by
  interval_cases j
  · exact pair_02_00
  · exact pair_02_01
  · exact pair_02_02

end Frankl.Certificate
