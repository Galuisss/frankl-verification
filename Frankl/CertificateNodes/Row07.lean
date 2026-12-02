import Frankl.CertificateNodes.Row05

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_07_00 :
    Real.log 2 * nodeT 7 * nodeT 0 ≤
      Real.binEntropy (nodeX 7 * nodeX 0 + nodeF 7 * nodeF 0) := by
  have h : 0 ≤ nodeX 7 * nodeX 0 + nodeF 7 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 7 * nodeX 0 + nodeF 7 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_07_01 :
    Real.log 2 * nodeT 7 * nodeT 1 ≤
      Real.binEntropy (nodeX 7 * nodeX 1 + nodeF 7 * nodeF 1) := by
  have hp : Real.log ((7/800 : ℚ) : ℝ) ≤ ((-4738701578609/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 7)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((793/800 : ℚ) : ℝ) ≤ ((-878850603/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/800 : ℚ)) (a := (-4738701578609/1000000000000 : ℚ))
      (b := (-878850603/100000000000 : ℚ)) (t := (84833536279/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_07_02 :
    Real.log 2 * nodeT 7 * nodeT 2 ≤
      Real.binEntropy (nodeX 7 * nodeX 2 + nodeF 7 * nodeF 2) := by
  have hp : Real.log ((7/400 : ℚ) : ℝ) ≤ ((-4045554398049/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((393/400 : ℚ) : ℝ) ≤ ((-3530987047/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/400 : ℚ)) (a := (-4045554398049/1000000000000 : ℚ))
      (b := (-3530987047/200000000000 : ℚ)) (t := (47993256499/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_07_03 :
    Real.log 2 * nodeT 7 * nodeT 3 ≤
      Real.binEntropy (nodeX 7 * nodeX 3 + nodeF 7 * nodeF 3) := by
  have hp : Real.log ((21/800 : ℚ) : ℝ) ≤ ((-3640089289941/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((779/800 : ℚ) : ℝ) ≤ ((-13300340897/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/800 : ℚ)) (a := (-3640089289941/1000000000000 : ℚ))
      (b := (-13300340897/500000000000 : ℚ)) (t := (859834257629/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_07_04 :
    Real.log 2 * nodeT 7 * nodeT 4 ≤
      Real.binEntropy (nodeX 7 * nodeX 4 + nodeF 7 * nodeF 4) := by
  have hp : Real.log ((7/200 : ℚ) : ℝ) ≤ ((-3352407217489/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((193/200 : ℚ) : ℝ) ≤ ((-890679441/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/200 : ℚ)) (a := (-3352407217489/1000000000000 : ℚ))
      (b := (-890679441/25000000000 : ℚ)) (t := (5420620537279/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_07_05 :
    Real.log 2 * nodeT 7 * nodeT 5 ≤
      Real.binEntropy (nodeX 7 * nodeX 5 + nodeF 7 * nodeF 5) := by
  have hp : Real.log ((7/160 : ℚ) : ℝ) ≤ ((-125170546647/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((153/160 : ℚ) : ℝ) ≤ ((-22367946919/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/160 : ℚ)) (a := (-125170546647/40000000000 : ℚ))
      (b := (-22367946919/500000000000 : ℚ)) (t := (806977968893/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_07_06 :
    Real.log 2 * nodeT 7 * nodeT 6 ≤
      Real.binEntropy (nodeX 7 * nodeX 6 + nodeF 7 * nodeF 6) := by
  have hp : Real.log ((21/400 : ℚ) : ℝ) ≤ ((-2946942109381/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((379/400 : ℚ) : ℝ) ≤ ((-26964171011/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/400 : ℚ)) (a := (-2946942109381/1000000000000 : ℚ))
      (b := (-26964171011/500000000000 : ℚ)) (t := (3708193241333/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_07_07 :
    Real.log 2 * nodeT 7 * nodeT 7 ≤
      Real.binEntropy (nodeX 7 * nodeX 7 + nodeF 7 * nodeF 7) := by
  have hp : Real.log ((49/800 : ℚ) : ℝ) ≤ ((-1396395714777/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((751/800 : ℚ) : ℝ) ≤ ((-632060759/10000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49/800 : ℚ)) (a := (-1396395714777/500000000000 : ℚ))
      (b := (-632060759/10000000000 : ℚ)) (t := (8309676787801/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_07 (j : ℕ) (hj : j ≤ 7) :
    Real.log 2 * nodeT 7 * nodeT j ≤
      Real.binEntropy (nodeX 7 * nodeX j + nodeF 7 * nodeF j) := by
  interval_cases j
  · exact pair_07_00
  · exact pair_07_01
  · exact pair_07_02
  · exact pair_07_03
  · exact pair_07_04
  · exact pair_07_05
  · exact pair_07_06
  · exact pair_07_07

end Frankl.Certificate
