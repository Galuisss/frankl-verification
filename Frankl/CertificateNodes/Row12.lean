import Frankl.CertificateNodes.Row10

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_12_00 :
    Real.log 2 * nodeT 12 * nodeT 0 ≤
      Real.binEntropy (nodeX 12 * nodeX 0 + nodeF 12 * nodeF 0) := by
  have h : 0 ≤ nodeX 12 * nodeX 0 + nodeF 12 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 12 * nodeX 0 + nodeF 12 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_12_01 :
    Real.log 2 * nodeT 12 * nodeT 1 ≤
      Real.binEntropy (nodeX 12 * nodeX 1 + nodeF 12 * nodeF 1) := by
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
      (b := (-15113637807/1000000000000 : ℚ)) (t := (233765524017/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_12_02 :
    Real.log 2 * nodeT 12 * nodeT 2 ≤
      Real.binEntropy (nodeX 12 * nodeX 2 + nodeF 12 * nodeF 2) := by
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
      (b := (-30459207481/1000000000000 : ℚ)) (t := (132249217077/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_12_03 :
    Real.log 2 * nodeT 12 * nodeT 3 ≤
      Real.binEntropy (nodeX 12 * nodeX 3 + nodeF 12 * nodeF 3) := by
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
      (b := (-23021969249/500000000000 : ℚ)) (t := (2369341355067/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_12_04 :
    Real.log 2 * nodeT 12 * nodeT 4 ≤
      Real.binEntropy (nodeX 12 * nodeX 4 + nodeF 12 * nodeF 4) := by
  have hp : Real.log ((3/50 : ℚ) : ℝ) ≤ ((-2813410716757/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((47/50 : ℚ) : ℝ) ≤ ((-12375080743/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/50 : ℚ)) (a := (-2813410716757/1000000000000 : ℚ))
      (b := (-12375080743/200000000000 : ℚ)) (t := (14936948947017/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_12_05 :
    Real.log 2 * nodeT 12 * nodeT 5 ≤
      Real.binEntropy (nodeX 12 * nodeX 5 + nodeF 12 * nodeF 5) := by
  have hp : Real.log ((3/40 : ℚ) : ℝ) ≤ ((-1295133582721/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((37/40 : ℚ) : ℝ) ≤ ((-38980770733/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/40 : ℚ)) (a := (-1295133582721/500000000000 : ℚ))
      (b := (-38980770733/500000000000 : ℚ)) (t := (2223691667739/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_12_06 :
    Real.log 2 * nodeT 12 * nodeT 6 ≤
      Real.binEntropy (nodeX 12 * nodeX 6 + nodeF 12 * nodeF 6) := by
  have hp : Real.log ((9/100 : ℚ) : ℝ) ≤ ((-300993201081/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((91/100 : ℚ) : ℝ) ≤ ((-23577669867/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/100 : ℚ)) (a := (-300993201081/125000000000 : ℚ))
      (b := (-23577669867/250000000000 : ℚ)) (t := (10218219989859/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_12_07 :
    Real.log 2 * nodeT 12 * nodeT 7 ≤
      Real.binEntropy (nodeX 12 * nodeX 7 + nodeF 12 * nodeF 7) := by
  have hp : Real.log ((21/200 : ℚ) : ℝ) ≤ ((-2253794928821/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((179/200 : ℚ) : ℝ) ≤ ((-433326409/3906250000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/200 : ℚ)) (a := (-2253794928821/1000000000000 : ℚ))
      (b := (-433326409/3906250000 : ℚ)) (t := (22897972121823/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_12_08 :
    Real.log 2 * nodeT 12 * nodeT 8 ≤
      Real.binEntropy (nodeX 12 * nodeX 8 + nodeF 12 * nodeF 8) := by
  have hp : Real.log ((3/25 : ℚ) : ℝ) ≤ ((-2120263536197/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((22/25 : ℚ) : ℝ) ≤ ((-63916685753/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/25 : ℚ)) (a := (-2120263536197/1000000000000 : ℚ))
      (b := (-63916685753/500000000000 : ℚ)) (t := (25092535440771/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_12_09 :
    Real.log 2 * nodeT 12 * nodeT 9 ≤
      Real.binEntropy (nodeX 12 * nodeX 9 + nodeF 12 * nodeF 9) := by
  have hp : Real.log ((27/200 : ℚ) : ℝ) ≤ ((-100124025027/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((173/200 : ℚ) : ℝ) ≤ ((-145025772047/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27/200 : ℚ)) (a := (-100124025027/50000000000 : ℚ))
      (b := (-145025772047/1000000000000 : ℚ)) (t := (53846385968313/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_12_10 :
    Real.log 2 * nodeT 12 * nodeT 10 ≤
      Real.binEntropy (nodeX 12 * nodeX 10 + nodeF 12 * nodeF 10) := by
  have hp : Real.log ((3/20 : ℚ) : ℝ) ≤ ((-948559992441/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((17/20 : ℚ) : ℝ) ≤ ((-81259464747/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/20 : ℚ)) (a := (-948559992441/500000000000 : ℚ))
      (b := (-81259464747/500000000000 : ℚ)) (t := (28601838198441/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_12_11 :
    Real.log 2 * nodeT 12 * nodeT 11 ≤
      Real.binEntropy (nodeX 12 * nodeX 11 + nodeF 12 * nodeF 11) := by
  have hp : Real.log ((33/200 : ℚ) : ℝ) ≤ ((-900904902539/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((167/200 : ℚ) : ℝ) ≤ ((-11270222133/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33/200 : ℚ)) (a := (-900904902539/500000000000 : ℚ))
      (b := (-11270222133/62500000000 : ℚ)) (t := (60280851719979/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_12_12 :
    Real.log 2 * nodeT 12 * nodeT 12 ≤
      Real.binEntropy (nodeX 12 * nodeX 12 + nodeF 12 * nodeF 12) := by
  have hp : Real.log ((9/50 : ℚ) : ℝ) ≤ ((-214349803511/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((41/50 : ℚ) : ℝ) ≤ ((-1240318367/6250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/50 : ℚ)) (a := (-214349803511/125000000000 : ℚ))
      (b := (-1240318367/6250000000 : ℚ)) (t := (63097174617129/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_12 (j : ℕ) (hj : j ≤ 12) :
    Real.log 2 * nodeT 12 * nodeT j ≤
      Real.binEntropy (nodeX 12 * nodeX j + nodeF 12 * nodeF j) := by
  interval_cases j
  · exact pair_12_00
  · exact pair_12_01
  · exact pair_12_02
  · exact pair_12_03
  · exact pair_12_04
  · exact pair_12_05
  · exact pair_12_06
  · exact pair_12_07
  · exact pair_12_08
  · exact pair_12_09
  · exact pair_12_10
  · exact pair_12_11
  · exact pair_12_12

end Frankl.Certificate
