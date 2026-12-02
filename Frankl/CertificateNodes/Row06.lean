import Frankl.CertificateNodes.Row04

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_06_00 :
    Real.log 2 * nodeT 6 * nodeT 0 ≤
      Real.binEntropy (nodeX 6 * nodeX 0 + nodeF 6 * nodeF 0) := by
  have h : 0 ≤ nodeX 6 * nodeX 0 + nodeF 6 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 6 * nodeX 0 + nodeF 6 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_06_01 :
    Real.log 2 * nodeT 6 * nodeT 1 ≤
      Real.binEntropy (nodeX 6 * nodeX 1 + nodeF 6 * nodeF 1) := by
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
      (b := (-7528266417/1000000000000 : ℚ)) (t := (37856965307/625000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_06_02 :
    Real.log 2 * nodeT 6 * nodeT 2 ≤
      Real.binEntropy (nodeX 6 * nodeX 2 + nodeF 6 * nodeF 2) := by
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
      (b := (-15113637807/1000000000000 : ℚ)) (t := (21416990567/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_06_03 :
    Real.log 2 * nodeT 6 * nodeT 3 ≤
      Real.binEntropy (nodeX 6 * nodeX 3 + nodeF 6 * nodeF 3) := by
  have hp : Real.log ((9/400 : ℚ) : ℝ) ≤ ((-474279996221/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((391/400 : ℚ) : ℝ) ≤ ((-22756987119/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/400 : ℚ)) (a := (-474279996221/125000000000 : ℚ))
      (b := (-22756987119/1000000000000 : ℚ)) (t := (383701034857/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_06_04 :
    Real.log 2 * nodeT 6 * nodeT 4 ≤
      Real.binEntropy (nodeX 6 * nodeX 4 + nodeF 6 * nodeF 4) := by
  have hp : Real.log ((3/100 : ℚ) : ℝ) ≤ ((-876639474329/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((97/100 : ℚ) : ℝ) ≤ ((-30459207481/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/100 : ℚ)) (a := (-876639474329/250000000000 : ℚ))
      (b := (-30459207481/1000000000000 : ℚ)) (t := (2418951898307/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_06_05 :
    Real.log 2 * nodeT 6 * nodeT 5 ≤
      Real.binEntropy (nodeX 6 * nodeX 5 + nodeF 6 * nodeF 5) := by
  have hp : Real.log ((3/80 : ℚ) : ℝ) ≤ ((-1641707173001/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((77/80 : ℚ) : ℝ) ≤ ((-38221212817/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/80 : ℚ)) (a := (-1641707173001/500000000000 : ℚ))
      (b := (-38221212817/1000000000000 : ℚ)) (t := (360113916169/1562500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_06_06 :
    Real.log 2 * nodeT 6 * nodeT 6 ≤
      Real.binEntropy (nodeX 6 * nodeX 6 + nodeF 6 * nodeF 6) := by
  have hp : Real.log ((9/200 : ℚ) : ℝ) ≤ ((-387636598651/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((191/200 : ℚ) : ℝ) ≤ ((-23021969249/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/200 : ℚ)) (a := (-387636598651/125000000000 : ℚ))
      (b := (-23021969249/500000000000 : ℚ)) (t := (1654781222689/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_06 (j : ℕ) (hj : j ≤ 6) :
    Real.log 2 * nodeT 6 * nodeT j ≤
      Real.binEntropy (nodeX 6 * nodeX j + nodeF 6 * nodeF j) := by
  interval_cases j
  · exact pair_06_00
  · exact pair_06_01
  · exact pair_06_02
  · exact pair_06_03
  · exact pair_06_04
  · exact pair_06_05
  · exact pair_06_06

end Frankl.Certificate
