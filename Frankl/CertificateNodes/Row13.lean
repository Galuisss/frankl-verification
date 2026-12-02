import Frankl.CertificateNodes.Row11

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_13_00 :
    Real.log 2 * nodeT 13 * nodeT 0 ≤
      Real.binEntropy (nodeX 13 * nodeX 0 + nodeF 13 * nodeF 0) := by
  have h : 0 ≤ nodeX 13 * nodeX 0 + nodeF 13 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 13 * nodeX 0 + nodeF 13 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_13_01 :
    Real.log 2 * nodeT 13 * nodeT 1 ≤
      Real.binEntropy (nodeX 13 * nodeX 1 + nodeF 13 * nodeF 1) := by
  have hp : Real.log ((13/800 : ℚ) : ℝ) ≤ ((-4119662370203/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((787/800 : ℚ) : ℝ) ≤ ((-16383479247/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13/800 : ℚ)) (a := (-4119662370203/1000000000000 : ℚ))
      (b := (-16383479247/1000000000000 : ℚ)) (t := (121645742657/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_13_02 :
    Real.log 2 * nodeT 13 * nodeT 2 ≤
      Real.binEntropy (nodeX 13 * nodeX 2 + nodeF 13 * nodeF 2) := by
  have hp : Real.log ((13/400 : ℚ) : ℝ) ≤ ((-3426515189643/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((387/400 : ℚ) : ℝ) ≤ ((-1321594163/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13/400 : ℚ)) (a := (-3426515189643/1000000000000 : ℚ))
      (b := (-1321594163/40000000000 : ℚ)) (t := (68819190917/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_13_03 :
    Real.log 2 * nodeT 13 * nodeT 3 ≤
      Real.binEntropy (nodeX 13 * nodeX 3 + nodeF 13 * nodeF 3) := by
  have hp : Real.log ((39/800 : ℚ) : ℝ) ≤ ((-604210016307/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((761/800 : ℚ) : ℝ) ≤ ((-49978369803/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39/800 : ℚ)) (a := (-604210016307/200000000000 : ℚ))
      (b := (-49978369803/1000000000000 : ℚ)) (t := (1232946089707/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_13_04 :
    Real.log 2 * nodeT 13 * nodeT 4 ≤
      Real.binEntropy (nodeX 13 * nodeX 4 + nodeF 13 * nodeF 4) := by
  have hp : Real.log ((13/200 : ℚ) : ℝ) ≤ ((-2733368009083/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((187/200 : ℚ) : ℝ) ≤ ((-6720874969/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13/200 : ℚ)) (a := (-2733368009083/1000000000000 : ℚ))
      (b := (-6720874969/100000000000 : ℚ)) (t := (7772815325657/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_13_05 :
    Real.log 2 * nodeT 13 * nodeT 5 ≤
      Real.binEntropy (nodeX 13 * nodeX 5 + nodeF 13 * nodeF 5) := by
  have hp : Real.log ((13/160 : ℚ) : ℝ) ≤ ((-2510224457769/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((147/160 : ℚ) : ℝ) ≤ ((-21185307113/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13/160 : ℚ)) (a := (-2510224457769/1000000000000 : ℚ))
      (b := (-21185307113/250000000000 : ℚ)) (t := (1157153628619/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_13_06 :
    Real.log 2 * nodeT 13 * nodeT 6 ≤
      Real.binEntropy (nodeX 13 * nodeX 6 + nodeF 13 * nodeF 6) := by
  have hp : Real.log ((39/400 : ℚ) : ℝ) ≤ ((-93116116039/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((361/400 : ℚ) : ℝ) ≤ ((-25646647193/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39/400 : ℚ)) (a := (-93116116039/40000000000 : ℚ))
      (b := (-25646647193/250000000000 : ℚ)) (t := (5317306581139/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_13_07 :
    Real.log 2 * nodeT 13 * nodeT 7 ≤
      Real.binEntropy (nodeX 13 * nodeX 7 + nodeF 13 * nodeF 7) := by
  have hp : Real.log ((91/800 : ℚ) : ℝ) ≤ ((-543438055287/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((709/800 : ℚ) : ℝ) ≤ ((-30189050283/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (91/800 : ℚ)) (a := (-543438055287/250000000000 : ℚ))
      (b := (-30189050283/250000000000 : ℚ)) (t := (11915533035983/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_13_08 :
    Real.log 2 * nodeT 13 * nodeT 8 ≤
      Real.binEntropy (nodeX 13 * nodeX 8 + nodeF 13 * nodeF 8) := by
  have hp : Real.log ((13/100 : ℚ) : ℝ) ≤ ((-2040220828523/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((87/100 : ℚ) : ℝ) ≤ ((-13926206733/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13/100 : ℚ)) (a := (-2040220828523/1000000000000 : ℚ))
      (b := (-13926206733/100000000000 : ℚ)) (t := (13057528999091/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_13_09 :
    Real.log 2 * nodeT 13 * nodeT 9 ≤
      Real.binEntropy (nodeX 13 * nodeX 9 + nodeF 13 * nodeF 9) := by
  have hp : Real.log ((117/800 : ℚ) : ℝ) ≤ ((-1922437792867/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((683/800 : ℚ) : ℝ) ≤ ((-79058434047/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (117/800 : ℚ)) (a := (-1922437792867/1000000000000 : ℚ))
      (b := (-79058434047/500000000000 : ℚ)) (t := (28020314963273/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_13_10 :
    Real.log 2 * nodeT 13 * nodeT 10 ≤
      Real.binEntropy (nodeX 13 * nodeX 10 + nodeF 13 * nodeF 10) := by
  have hp : Real.log ((13/80 : ℚ) : ℝ) ≤ ((-1817077277209/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((67/80 : ℚ) : ℝ) ≤ ((-177334015279/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13/80 : ℚ)) (a := (-1817077277209/1000000000000 : ℚ))
      (b := (-177334015279/1000000000000 : ℚ)) (t := (14883682543161/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_13_11 :
    Real.log 2 * nodeT 13 * nodeT 11 ≤
      Real.binEntropy (nodeX 13 * nodeX 11 + nodeF 13 * nodeF 11) := by
  have hp : Real.log ((143/800 : ℚ) : ℝ) ≤ ((-344353419481/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((657/800 : ℚ) : ℝ) ≤ ((-9846385459/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (143/800 : ℚ)) (a := (-344353419481/200000000000 : ℚ))
      (b := (-9846385459/50000000000 : ℚ)) (t := (31368650301659/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_13_12 :
    Real.log 2 * nodeT 13 * nodeT 12 ≤
      Real.binEntropy (nodeX 13 * nodeX 12 + nodeF 13 * nodeF 12) := by
  have hp : Real.log ((39/200 : ℚ) : ℝ) ≤ ((-326951144083/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((161/200 : ℚ) : ℝ) ≤ ((-5422825039/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39/200 : ℚ)) (a := (-326951144083/200000000000 : ℚ))
      (b := (-5422825039/25000000000 : ℚ)) (t := (32834194426809/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_13_13 :
    Real.log 2 * nodeT 13 * nodeT 13 ≤
      Real.binEntropy (nodeX 13 * nodeX 13 + nodeF 13 * nodeF 13) := by
  have hp : Real.log ((169/800 : ℚ) : ℝ) ≤ ((-1554713012741/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((631/800 : ℚ) : ℝ) ≤ ((-237305865123/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (169/800 : ℚ)) (a := (-1554713012741/1000000000000 : ℚ))
      (b := (-237305865123/1000000000000 : ℚ)) (t := (17086095062089/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_13 (j : ℕ) (hj : j ≤ 13) :
    Real.log 2 * nodeT 13 * nodeT j ≤
      Real.binEntropy (nodeX 13 * nodeX j + nodeF 13 * nodeF j) := by
  interval_cases j
  · exact pair_13_00
  · exact pair_13_01
  · exact pair_13_02
  · exact pair_13_03
  · exact pair_13_04
  · exact pair_13_05
  · exact pair_13_06
  · exact pair_13_07
  · exact pair_13_08
  · exact pair_13_09
  · exact pair_13_10
  · exact pair_13_11
  · exact pair_13_12
  · exact pair_13_13

end Frankl.Certificate
