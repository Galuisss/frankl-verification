import Frankl.CertificateNodes.Row14

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_16_00 :
    Real.log 2 * nodeT 16 * nodeT 0 ≤
      Real.binEntropy (nodeX 16 * nodeX 0 + nodeF 16 * nodeF 0) := by
  have h : 0 ≤ nodeX 16 * nodeX 0 + nodeF 16 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 16 * nodeX 0 + nodeF 16 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_16_01 :
    Real.log 2 * nodeT 16 * nodeT 1 ≤
      Real.binEntropy (nodeX 16 * nodeX 1 + nodeF 16 * nodeF 1) := by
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
      (b := (-10101353657/500000000000 : ℚ)) (t := (53372993551/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_02 :
    Real.log 2 * nodeT 16 * nodeT 2 ≤
      Real.binEntropy (nodeX 16 * nodeX 2 + nodeF 16 * nodeF 2) := by
  have hp : Real.log ((1/25 : ℚ) : ℝ) ≤ ((-643775164973/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24/25 : ℚ) : ℝ) ≤ ((-40821994517/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/25 : ℚ)) (a := (-643775164973/200000000000 : ℚ))
      (b := (-40821994517/1000000000000 : ℚ)) (t := (30194942731/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_03 :
    Real.log 2 * nodeT 16 * nodeT 3 ≤
      Real.binEntropy (nodeX 16 * nodeX 3 + nodeF 16 * nodeF 3) := by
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
      (b := (-12375080743/200000000000 : ℚ)) (t := (540964461701/2000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_04 :
    Real.log 2 * nodeT 16 * nodeT 4 ≤
      Real.binEntropy (nodeX 16 * nodeX 4 + nodeF 16 * nodeF 4) := by
  have hp : Real.log ((2/25 : ℚ) : ℝ) ≤ ((-505145728861/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23/25 : ℚ) : ℝ) ≤ ((-10422701117/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2/25 : ℚ)) (a := (-505145728861/200000000000 : ℚ))
      (b := (-10422701117/125000000000 : ℚ)) (t := (3410381762551/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_05 :
    Real.log 2 * nodeT 16 * nodeT 5 ≤
      Real.binEntropy (nodeX 16 * nodeX 5 + nodeF 16 * nodeF 5) := by
  have hp : Real.log ((1/10 : ℚ) : ℝ) ≤ ((-2302585092991/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((9/10 : ℚ) : ℝ) ≤ ((-52680257827/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/10 : ℚ)) (a := (-2302585092991/1000000000000 : ℚ))
      (b := (-52680257827/500000000000 : ℚ)) (t := (507709943717/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_06 :
    Real.log 2 * nodeT 16 * nodeT 6 ≤
      Real.binEntropy (nodeX 16 * nodeX 6 + nodeF 16 * nodeF 6) := by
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
      (b := (-63916685753/500000000000 : ℚ)) (t := (2333008650077/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_07 :
    Real.log 2 * nodeT 16 * nodeT 7 ≤
      Real.binEntropy (nodeX 16 * nodeX 7 + nodeF 16 * nodeF 7) := by
  have hp : Real.log ((7/50 : ℚ) : ℝ) ≤ ((-1966112856369/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((43/50 : ℚ) : ℝ) ≤ ((-150822889731/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/50 : ℚ)) (a := (-1966112856369/1000000000000 : ℚ))
      (b := (-150822889731/1000000000000 : ℚ)) (t := (5228030623969/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_08 :
    Real.log 2 * nodeT 16 * nodeT 8 ≤
      Real.binEntropy (nodeX 16 * nodeX 8 + nodeF 16 * nodeF 8) := by
  have hp : Real.log ((4/25 : ℚ) : ℝ) ≤ ((-366516292749/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((21/25 : ℚ) : ℝ) ≤ ((-174353387141/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4/25 : ℚ)) (a := (-366516292749/200000000000 : ℚ))
      (b := (-174353387141/1000000000000 : ℚ)) (t := (5729090026813/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_09 :
    Real.log 2 * nodeT 16 * nodeT 9 ≤
      Real.binEntropy (nodeX 16 * nodeX 9 + nodeF 16 * nodeF 9) := by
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
      (b := (-1240318367/6250000000 : ℚ)) (t := (12294126018439/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_10 :
    Real.log 2 * nodeT 16 * nodeT 10 ≤
      Real.binEntropy (nodeX 16 * nodeX 10 + nodeF 16 * nodeF 10) := by
  have hp : Real.log ((1/5 : ℚ) : ℝ) ≤ ((-1609437912431/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((4/5 : ℚ) : ℝ) ≤ ((-223143551311/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/5 : ℚ)) (a := (-1609437912431/1000000000000 : ℚ))
      (b := (-223143551311/1000000000000 : ℚ)) (t := (6530328764823/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_11 :
    Real.log 2 * nodeT 16 * nodeT 11 ≤
      Real.binEntropy (nodeX 16 * nodeX 11 + nodeF 16 * nodeF 11) := by
  have hp : Real.log ((11/50 : ℚ) : ℝ) ≤ ((-757063866313/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((39/50 : ℚ) : ℝ) ≤ ((-49692271859/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11/50 : ℚ)) (a := (-757063866313/500000000000 : ℚ))
      (b := (-49692271859/200000000000 : ℚ)) (t := (13763233580437/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_12 :
    Real.log 2 * nodeT 16 * nodeT 12 ≤
      Real.binEntropy (nodeX 16 * nodeX 12 + nodeF 16 * nodeF 12) := by
  have hp : Real.log ((6/25 : ℚ) : ℝ) ≤ ((-1427116355637/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((19/25 : ℚ) : ℝ) ≤ ((-137218422849/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6/25 : ℚ)) (a := (-1427116355637/1000000000000 : ℚ))
      (b := (-137218422849/500000000000 : ℚ)) (t := (14406252196887/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_13 :
    Real.log 2 * nodeT 16 * nodeT 13 ≤
      Real.binEntropy (nodeX 16 * nodeX 13 + nodeF 16 * nodeF 13) := by
  have hp : Real.log ((13/50 : ℚ) : ℝ) ≤ ((-1347073647963/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((37/50 : ℚ) : ℝ) ≤ ((-15055254639/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13/50 : ℚ)) (a := (-1347073647963/1000000000000 : ℚ))
      (b := (-15055254639/50000000000 : ℚ)) (t := (7496653985927/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_14 :
    Real.log 2 * nodeT 16 * nodeT 14 ≤
      Real.binEntropy (nodeX 16 * nodeX 14 + nodeF 16 * nodeF 14) := by
  have hp : Real.log ((7/25 : ℚ) : ℝ) ≤ ((-1272965675809/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((18/25 : ℚ) : ℝ) ≤ ((-328504066969/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/25 : ℚ)) (a := (-1272965675809/1000000000000 : ℚ))
      (b := (-328504066969/1000000000000 : ℚ)) (t := (7763687620249/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_15 :
    Real.log 2 * nodeT 16 * nodeT 15 ≤
      Real.binEntropy (nodeX 16 * nodeX 15 + nodeF 16 * nodeF 15) := by
  have hp : Real.log ((3/10 : ℚ) : ℝ) ≤ ((-601986402161/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((7/10 : ℚ) : ℝ) ≤ ((-71334988787/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/10 : ℚ)) (a := (-601986402161/500000000000 : ℚ))
      (b := (-71334988787/200000000000 : ℚ)) (t := (16010935033611/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_16_16 :
    Real.log 2 * nodeT 16 * nodeT 16 ≤
      Real.binEntropy (nodeX 16 * nodeX 16 + nodeF 16 * nodeF 16) := by
  have hp : Real.log ((8/25 : ℚ) : ℝ) ≤ ((-227886856637/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((17/25 : ℚ) : ℝ) ≤ ((-48207810101/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8/25 : ℚ)) (a := (-227886856637/200000000000 : ℚ))
      (b := (-48207810101/125000000000 : ℚ)) (t := (3289213877161/4000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_16 (j : ℕ) (hj : j ≤ 16) :
    Real.log 2 * nodeT 16 * nodeT j ≤
      Real.binEntropy (nodeX 16 * nodeX j + nodeF 16 * nodeF j) := by
  interval_cases j
  · exact pair_16_00
  · exact pair_16_01
  · exact pair_16_02
  · exact pair_16_03
  · exact pair_16_04
  · exact pair_16_05
  · exact pair_16_06
  · exact pair_16_07
  · exact pair_16_08
  · exact pair_16_09
  · exact pair_16_10
  · exact pair_16_11
  · exact pair_16_12
  · exact pair_16_13
  · exact pair_16_14
  · exact pair_16_15
  · exact pair_16_16

end Frankl.Certificate
