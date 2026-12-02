import Frankl.CertificateNodes.Row03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_05_00 :
    Real.log 2 * nodeT 5 * nodeT 0 ≤
      Real.binEntropy (nodeX 5 * nodeX 0 + nodeF 5 * nodeF 0) := by
  have h : 0 ≤ nodeX 5 * nodeX 0 + nodeF 5 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 5 * nodeX 0 + nodeF 5 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_05_01 :
    Real.log 2 * nodeT 5 * nodeT 1 ≤
      Real.binEntropy (nodeX 5 * nodeX 1 + nodeF 5 * nodeF 1) := by
  have hp : Real.log ((1/160 : ℚ) : ℝ) ≤ ((-507517381523/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 8)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((159/160 : ℚ) : ℝ) ≤ ((-626961301/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/160 : ℚ)) (a := (-507517381523/100000000000 : ℚ))
      (b := (-626961301/100000000000 : ℚ)) (t := (8238442547/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_05_02 :
    Real.log 2 * nodeT 5 * nodeT 2 ≤
      Real.binEntropy (nodeX 5 * nodeX 2 + nodeF 5 * nodeF 2) := by
  have hp : Real.log ((1/80 : ℚ) : ℝ) ≤ ((-438202663467/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 7)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((79/80 : ℚ) : ℝ) ≤ ((-12578782203/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/80 : ℚ)) (a := (-438202663467/100000000000 : ℚ))
      (b := (-12578782203/1000000000000 : ℚ)) (t := (4660771007/48828125000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_05_03 :
    Real.log 2 * nodeT 5 * nodeT 3 ≤
      Real.binEntropy (nodeX 5 * nodeX 3 + nodeF 5 * nodeF 3) := by
  have hp : Real.log ((3/160 : ℚ) : ℝ) ≤ ((-1988280763281/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((157/160 : ℚ) : ℝ) ≤ ((-9464004941/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/160 : ℚ)) (a := (-1988280763281/500000000000 : ℚ))
      (b := (-9464004941/500000000000 : ℚ)) (t := (83501118097/625000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_05_04 :
    Real.log 2 * nodeT 5 * nodeT 4 ≤
      Real.binEntropy (nodeX 5 * nodeX 4 + nodeF 5 * nodeF 4) := by
  have hp : Real.log ((1/40 : ℚ) : ℝ) ≤ ((-368887945411/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((39/40 : ℚ) : ℝ) ≤ ((-25317807981/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/40 : ℚ)) (a := (-368887945411/100000000000 : ℚ))
      (b := (-25317807981/1000000000000 : ℚ)) (t := (526412935547/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_05_05 :
    Real.log 2 * nodeT 5 * nodeT 5 ≤
      Real.binEntropy (nodeX 5 * nodeX 5 + nodeF 5 * nodeF 5) := by
  have hp : Real.log ((1/32 : ℚ) : ℝ) ≤ ((-866433975699/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((31/32 : ℚ) : ℝ) ≤ ((-31748698311/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/32 : ℚ)) (a := (-866433975699/250000000000 : ℚ))
      (b := (-31748698311/1000000000000 : ℚ)) (t := (78368083249/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_05 (j : ℕ) (hj : j ≤ 5) :
    Real.log 2 * nodeT 5 * nodeT j ≤
      Real.binEntropy (nodeX 5 * nodeX j + nodeF 5 * nodeF j) := by
  interval_cases j
  · exact pair_05_00
  · exact pair_05_01
  · exact pair_05_02
  · exact pair_05_03
  · exact pair_05_04
  · exact pair_05_05

end Frankl.Certificate
