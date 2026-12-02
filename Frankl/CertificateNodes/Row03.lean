import Frankl.CertificateNodes.Row01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_03_00 :
    Real.log 2 * nodeT 3 * nodeT 0 ≤
      Real.binEntropy (nodeX 3 * nodeX 0 + nodeF 3 * nodeF 0) := by
  have h : 0 ≤ nodeX 3 * nodeX 0 + nodeF 3 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 3 * nodeX 0 + nodeF 3 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_03_01 :
    Real.log 2 * nodeT 3 * nodeT 1 ≤
      Real.binEntropy (nodeX 3 * nodeX 1 + nodeF 3 * nodeF 1) := by
  have hp : Real.log ((3/800 : ℚ) : ℝ) ≤ ((-1396499859749/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 9)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((797/800 : ℚ) : ℝ) ≤ ((-1878524437/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/800 : ℚ)) (a := (-1396499859749/250000000000 : ℚ))
      (b := (-1878524437/500000000000 : ℚ)) (t := (8778052691/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_03_02 :
    Real.log 2 * nodeT 3 * nodeT 2 ≤
      Real.binEntropy (nodeX 3 * nodeX 2 + nodeF 3 * nodeF 2) := by
  have hp : Real.log ((3/400 : ℚ) : ℝ) ≤ ((-1223213064609/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 8)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((397/400 : ℚ) : ℝ) ≤ ((-7528266417/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/400 : ℚ)) (a := (-1223213064609/250000000000 : ℚ))
      (b := (-7528266417/1000000000000 : ℚ)) (t := (4966047071/78125000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_03_03 :
    Real.log 2 * nodeT 3 * nodeT 3 ≤
      Real.binEntropy (nodeX 3 * nodeX 3 + nodeF 3 * nodeF 3) := by
  have hp : Real.log ((9/800 : ℚ) : ℝ) ≤ ((-560923393791/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 7)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((791/800 : ℚ) : ℝ) ≤ ((-11313759897/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/800 : ℚ)) (a := (-560923393791/125000000000 : ℚ))
      (b := (-11313759897/1000000000000 : ℚ)) (t := (88970361841/1000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_03 (j : ℕ) (hj : j ≤ 3) :
    Real.log 2 * nodeT 3 * nodeT j ≤
      Real.binEntropy (nodeX 3 * nodeX j + nodeF 3 * nodeF j) := by
  interval_cases j
  · exact pair_03_00
  · exact pair_03_01
  · exact pair_03_02
  · exact pair_03_03

end Frankl.Certificate
