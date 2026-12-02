import Frankl.CertificateNodes.Row02

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_04_00 :
    Real.log 2 * nodeT 4 * nodeT 0 ≤
      Real.binEntropy (nodeX 4 * nodeX 0 + nodeF 4 * nodeF 0) := by
  have h : 0 ≤ nodeX 4 * nodeX 0 + nodeF 4 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 4 * nodeX 0 + nodeF 4 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_04_01 :
    Real.log 2 * nodeT 4 * nodeT 1 ≤
      Real.binEntropy (nodeX 4 * nodeX 1 + nodeF 4 * nodeF 1) := by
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
      (b := (-250627091/50000000000 : ℚ)) (t := (55339145041/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_04_02 :
    Real.log 2 * nodeT 4 * nodeT 2 ≤
      Real.binEntropy (nodeX 4 * nodeX 2 + nodeF 4 * nodeF 2) := by
  have hp : Real.log ((1/100 : ℚ) : ℝ) ≤ ((-921034037197/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 7)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((99/100 : ℚ) : ℝ) ≤ ((-201006717/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/100 : ℚ)) (a := (-921034037197/200000000000 : ℚ))
      (b := (-201006717/20000000000 : ℚ)) (t := (31307262421/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_04_03 :
    Real.log 2 * nodeT 4 * nodeT 3 ≤
      Real.binEntropy (nodeX 4 * nodeX 3 + nodeF 4 * nodeF 3) := by
  have hp : Real.log ((3/200 : ℚ) : ℝ) ≤ ((-1049926269469/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 7)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((197/200 : ℚ) : ℝ) ≤ ((-15113637807/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/200 : ℚ)) (a := (-1049926269469/250000000000 : ℚ))
      (b := (-15113637807/1000000000000 : ℚ)) (t := (560892481691/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_04_04 :
    Real.log 2 * nodeT 4 * nodeT 4 ≤
      Real.binEntropy (nodeX 4 * nodeX 4 + nodeF 4 * nodeF 4) := by
  have hp : Real.log ((1/50 : ℚ) : ℝ) ≤ ((-156480920217/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49/50 : ℚ) : ℝ) ≤ ((-10101353657/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/50 : ℚ)) (a := (-156480920217/40000000000 : ℚ))
      (b := (-10101353657/500000000000 : ℚ)) (t := (3536013224041/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_04 (j : ℕ) (hj : j ≤ 4) :
    Real.log 2 * nodeT 4 * nodeT j ≤
      Real.binEntropy (nodeX 4 * nodeX j + nodeF 4 * nodeF j) := by
  interval_cases j
  · exact pair_04_00
  · exact pair_04_01
  · exact pair_04_02
  · exact pair_04_03
  · exact pair_04_04

end Frankl.Certificate
