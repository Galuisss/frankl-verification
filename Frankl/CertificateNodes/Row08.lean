import Frankl.CertificateNodes.Row06

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_08_00 :
    Real.log 2 * nodeT 8 * nodeT 0 ≤
      Real.binEntropy (nodeX 8 * nodeX 0 + nodeF 8 * nodeF 0) := by
  have h : 0 ≤ nodeX 8 * nodeX 0 + nodeF 8 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 8 * nodeX 0 + nodeF 8 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_08_01 :
    Real.log 2 * nodeT 8 * nodeT 1 ≤
      Real.binEntropy (nodeX 8 * nodeX 1 + nodeF 8 * nodeF 1) := by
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
      (b := (-201006717/20000000000 : ℚ)) (t := (92964062683/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_08_02 :
    Real.log 2 * nodeT 8 * nodeT 2 ≤
      Real.binEntropy (nodeX 8 * nodeX 2 + nodeF 8 * nodeF 2) := by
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
      (b := (-10101353657/500000000000 : ℚ)) (t := (52592975623/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_08_03 :
    Real.log 2 * nodeT 8 * nodeT 3 ≤
      Real.binEntropy (nodeX 8 * nodeX 3 + nodeF 8 * nodeF 3) := by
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
      (b := (-30459207481/1000000000000 : ℚ)) (t := (942241586633/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_08_04 :
    Real.log 2 * nodeT 8 * nodeT 4 ≤
      Real.binEntropy (nodeX 8 * nodeX 4 + nodeF 8 * nodeF 4) := by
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
      (b := (-40821994517/1000000000000 : ℚ)) (t := (5940137939683/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_08_05 :
    Real.log 2 * nodeT 8 * nodeT 5 ≤
      Real.binEntropy (nodeX 8 * nodeX 5 + nodeF 8 * nodeF 5) := by
  have hp : Real.log ((1/20 : ℚ) : ℝ) ≤ ((-59914645471/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((19/20 : ℚ) : ℝ) ≤ ((-3205830899/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/20 : ℚ)) (a := (-59914645471/20000000000 : ℚ))
      (b := (-3205830899/62500000000 : ℚ)) (t := (884319501161/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_08_06 :
    Real.log 2 * nodeT 8 * nodeT 6 ≤
      Real.binEntropy (nodeX 8 * nodeX 6 + nodeF 8 * nodeF 6) := by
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
      (b := (-12375080743/200000000000 : ℚ)) (t := (4063589991041/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_08_07 :
    Real.log 2 * nodeT 8 * nodeT 7 ≤
      Real.binEntropy (nodeX 8 * nodeX 7 + nodeF 8 * nodeF 7) := by
  have hp : Real.log ((7/100 : ℚ) : ℝ) ≤ ((-2659260036929/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((93/100 : ℚ) : ℝ) ≤ ((-72570692831/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/100 : ℚ)) (a := (-2659260036929/1000000000000 : ℚ))
      (b := (-72570692831/1000000000000 : ℚ)) (t := (9106084075477/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_08_08 :
    Real.log 2 * nodeT 8 * nodeT 8 ≤
      Real.binEntropy (nodeX 8 * nodeX 8 + nodeF 8 * nodeF 8) := by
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
      (b := (-10422701117/125000000000 : ℚ)) (t := (9978819791329/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_08 (j : ℕ) (hj : j ≤ 8) :
    Real.log 2 * nodeT 8 * nodeT j ≤
      Real.binEntropy (nodeX 8 * nodeX j + nodeF 8 * nodeF j) := by
  interval_cases j
  · exact pair_08_00
  · exact pair_08_01
  · exact pair_08_02
  · exact pair_08_03
  · exact pair_08_04
  · exact pair_08_05
  · exact pair_08_06
  · exact pair_08_07
  · exact pair_08_08

end Frankl.Certificate
