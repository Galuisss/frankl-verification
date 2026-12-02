import Frankl.CertificateNodes.Row29

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_31_00 :
    Real.log 2 * nodeT 31 * nodeT 0 ≤
      Real.binEntropy (nodeX 31 * nodeX 0 + nodeF 31 * nodeF 0) := by
  have h : 0 ≤ nodeX 31 * nodeX 0 + nodeF 31 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 31 * nodeX 0 + nodeF 31 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_31_01 :
    Real.log 2 * nodeT 31 * nodeT 1 ≤
      Real.binEntropy (nodeX 31 * nodeX 1 + nodeF 31 * nodeF 1) := by
  have hp : Real.log ((9776871/400000000 : ℚ) : ℝ) ≤ ((-3711445052899/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((390223129/400000000 : ℚ) : ℝ) ≤ ((-24745845941/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9776871/400000000 : ℚ)) (a := (-3711445052899/1000000000000 : ℚ))
      (b := (-24745845941/1000000000000 : ℚ)) (t := (2298964051/19531250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_02 :
    Real.log 2 * nodeT 31 * nodeT 2 ≤
      Real.binEntropy (nodeX 31 * nodeX 2 + nodeF 31 * nodeF 2) := by
  have hp : Real.log ((9776871/200000000 : ℚ) : ℝ) ≤ ((-3018297872339/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((190223129/200000000 : ℚ) : ℝ) ≤ ((-50119620251/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9776871/200000000 : ℚ)) (a := (-3018297872339/1000000000000 : ℚ))
      (b := (-50119620251/1000000000000 : ℚ)) (t := (1300603231/6103515625 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_03 :
    Real.log 2 * nodeT 31 * nodeT 3 ≤
      Real.binEntropy (nodeX 31 * nodeX 3 + nodeF 31 * nodeF 3) := by
  have hp : Real.log ((29330613/400000000 : ℚ) : ℝ) ≤ ((-2612832764231/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((370669387/400000000 : ℚ) : ℝ) ≤ ((-1903850549/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (29330613/400000000 : ℚ)) (a := (-2612832764231/1000000000000 : ℚ))
      (b := (-1903850549/25000000000 : ℚ)) (t := (23301257201/78125000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_04 :
    Real.log 2 * nodeT 31 * nodeT 4 ≤
      Real.binEntropy (nodeX 31 * nodeX 4 + nodeF 31 * nodeF 4) := by
  have hp : Real.log ((9776871/100000000 : ℚ) : ℝ) ≤ ((-2325150691779/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((90223129/100000000 : ℚ) : ℝ) ≤ ((-102884372717/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9776871/100000000 : ℚ)) (a := (-2325150691779/1000000000000 : ℚ))
      (b := (-102884372717/1000000000000 : ℚ)) (t := (146897233051/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_05 :
    Real.log 2 * nodeT 31 * nodeT 5 ≤
      Real.binEntropy (nodeX 31 * nodeX 5 + nodeF 31 * nodeF 5) := by
  have hp : Real.log ((9776871/80000000 : ℚ) : ℝ) ≤ ((-420401428093/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((70223129/80000000 : ℚ) : ℝ) ≤ ((-16293613121/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9776871/80000000 : ℚ)) (a := (-420401428093/200000000000 : ℚ))
      (b := (-16293613121/125000000000 : ℚ)) (t := (21868867217/48828125000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_06 :
    Real.log 2 * nodeT 31 * nodeT 6 ≤
      Real.binEntropy (nodeX 31 * nodeX 6 + nodeF 31 * nodeF 6) := by
  have hp : Real.log ((29330613/200000000 : ℚ) : ℝ) ≤ ((-1919685583671/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((170669387/200000000 : ℚ) : ℝ) ≤ ((-158589090847/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (29330613/200000000 : ℚ)) (a := (-1919685583671/1000000000000 : ℚ))
      (b := (-158589090847/1000000000000 : ℚ)) (t := (100490953577/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_07 :
    Real.log 2 * nodeT 31 * nodeT 7 ≤
      Real.binEntropy (nodeX 31 * nodeX 7 + nodeF 31 * nodeF 7) := by
  have hp : Real.log ((68438097/400000000 : ℚ) : ℝ) ≤ ((-441383725961/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((331561903/400000000 : ℚ) : ℝ) ≤ ((-187650018863/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (68438097/400000000 : ℚ)) (a := (-441383725961/250000000000 : ℚ))
      (b := (-187650018863/1000000000000 : ℚ)) (t := (225189813469/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_08 :
    Real.log 2 * nodeT 31 * nodeT 8 ≤
      Real.binEntropy (nodeX 31 * nodeX 8 + nodeF 31 * nodeF 8) := by
  have hp : Real.log ((9776871/50000000 : ℚ) : ℝ) ≤ ((-81600175561/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((40223129/50000000 : ℚ) : ℝ) ≤ ((-21758082699/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9776871/50000000 : ℚ)) (a := (-81600175561/50000000000 : ℚ))
      (b := (-21758082699/100000000000 : ℚ)) (t := (246772218313/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_09 :
    Real.log 2 * nodeT 31 * nodeT 9 ≤
      Real.binEntropy (nodeX 31 * nodeX 9 + nodeF 31 * nodeF 9) := by
  have hp : Real.log ((87991839/400000000 : ℚ) : ℝ) ≤ ((-1514220475563/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((312008161/400000000 : ℚ) : ℝ) ≤ ((-124217601293/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (87991839/400000000 : ℚ)) (a := (-1514220475563/1000000000000 : ℚ))
      (b := (-124217601293/500000000000 : ℚ)) (t := (529551592939/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_10 :
    Real.log 2 * nodeT 31 * nodeT 10 ≤
      Real.binEntropy (nodeX 31 * nodeX 10 + nodeF 31 * nodeF 10) := by
  have hp : Real.log ((9776871/40000000 : ℚ) : ℝ) ≤ ((-281771991981/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((30223129/40000000 : ℚ) : ℝ) ≤ ((-70067990481/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9776871/40000000 : ℚ)) (a := (-281771991981/200000000000 : ℚ))
      (b := (-70067990481/250000000000 : ℚ)) (t := (281284411323/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_11 :
    Real.log 2 * nodeT 31 * nodeT 11 ≤
      Real.binEntropy (nodeX 31 * nodeX 11 + nodeF 31 * nodeF 11) := by
  have hp : Real.log ((107545581/400000000 : ℚ) : ℝ) ≤ ((-1313549780101/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((292454419/400000000 : ℚ) : ℝ) ≤ ((-156577862527/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (107545581/400000000 : ℚ)) (a := (-1313549780101/1000000000000 : ℚ))
      (b := (-156577862527/500000000000 : ℚ)) (t := (592831263937/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_12 :
    Real.log 2 * nodeT 31 * nodeT 12 ≤
      Real.binEntropy (nodeX 31 * nodeX 12 + nodeF 31 * nodeF 12) := by
  have hp : Real.log ((29330613/100000000 : ℚ) : ℝ) ≤ ((-1226538403111/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((70669387/100000000 : ℚ) : ℝ) ≤ ((-347157705439/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (29330613/100000000 : ℚ)) (a := (-1226538403111/1000000000000 : ℚ))
      (b := (-347157705439/1000000000000 : ℚ)) (t := (620528355387/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_13 :
    Real.log 2 * nodeT 31 * nodeT 13 ≤
      Real.binEntropy (nodeX 31 * nodeX 13 + nodeF 31 * nodeF 13) := by
  have hp : Real.log ((127099323/400000000 : ℚ) : ℝ) ≤ ((-573247847719/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((272900677/400000000 : ℚ) : ℝ) ≤ ((-382356638631/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (127099323/400000000 : ℚ)) (a := (-573247847719/500000000000 : ℚ))
      (b := (-382356638631/1000000000000 : ℚ)) (t := (322907464427/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_14 :
    Real.log 2 * nodeT 31 * nodeT 14 ≤
      Real.binEntropy (nodeX 31 * nodeX 14 + nodeF 31 * nodeF 14) := by
  have hp : Real.log ((68438097/200000000 : ℚ) : ℝ) ≤ ((-268096930821/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((131561903/200000000 : ℚ) : ℝ) ≤ ((-83767976089/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (68438097/200000000 : ℚ)) (a := (-268096930821/250000000000 : ℚ))
      (b := (-83767976089/200000000000 : ℚ)) (t := (334409549749/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_15 :
    Real.log 2 * nodeT 31 * nodeT 15 ≤
      Real.binEntropy (nodeX 31 * nodeX 15 + nodeF 31 * nodeF 15) := by
  have hp : Real.log ((29330613/80000000 : ℚ) : ℝ) ≤ ((-1003394851797/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((50669387/80000000 : ℚ) : ℝ) ≤ ((-57088089143/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (29330613/80000000 : ℚ)) (a := (-1003394851797/1000000000000 : ℚ))
      (b := (-57088089143/125000000000 : ℚ)) (t := (689647734111/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_16 :
    Real.log 2 * nodeT 31 * nodeT 16 ≤
      Real.binEntropy (nodeX 31 * nodeX 16 + nodeF 31 * nodeF 16) := by
  have hp : Real.log ((9776871/25000000 : ℚ) : ℝ) ≤ ((-46942816533/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((15223129/25000000 : ℚ) : ℝ) ≤ ((-124014977201/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9776871/25000000 : ℚ)) (a := (-46942816533/50000000000 : ℚ))
      (b := (-124014977201/250000000000 : ℚ)) (t := (141678102661/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_17 :
    Real.log 2 * nodeT 31 * nodeT 17 ≤
      Real.binEntropy (nodeX 31 * nodeX 17 + nodeF 31 * nodeF 17) := by
  have hp : Real.log ((166206807/400000000 : ℚ) : ℝ) ≤ ((-878231708843/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((233793193/400000000 : ℚ) : ℝ) ≤ ((-268513806559/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (166206807/400000000 : ℚ)) (a := (-878231708843/1000000000000 : ℚ))
      (b := (-268513806559/500000000000 : ℚ)) (t := (725123134391/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_18 :
    Real.log 2 * nodeT 31 * nodeT 18 ≤
      Real.binEntropy (nodeX 31 * nodeX 18 + nodeF 31 * nodeF 18) := by
  have hp : Real.log ((87991839/200000000 : ℚ) : ℝ) ≤ ((-821073295003/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((112008161/200000000 : ℚ) : ℝ) ≤ ((-579745631833/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (87991839/200000000 : ℚ)) (a := (-821073295003/1000000000000 : ℚ))
      (b := (-579745631833/1000000000000 : ℚ)) (t := (184977277029/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_19 :
    Real.log 2 * nodeT 31 * nodeT 19 ≤
      Real.binEntropy (nodeX 31 * nodeX 19 + nodeF 31 * nodeF 19) := by
  have hp : Real.log ((185760549/400000000 : ℚ) : ℝ) ≤ ((-767006073733/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((214239451/400000000 : ℚ) : ℝ) ≤ ((-1219473101/1953125000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (185760549/400000000 : ℚ)) (a := (-767006073733/1000000000000 : ℚ))
      (b := (-1219473101/1953125000 : ℚ)) (t := (150560389199/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_20 :
    Real.log 2 * nodeT 31 * nodeT 20 ≤
      Real.binEntropy (nodeX 31 * nodeX 20 + nodeF 31 * nodeF 20) := by
  have hp : Real.log ((9776871/20000000 : ℚ) : ℝ) ≤ ((-143142555869/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((10223129/20000000 : ℚ) : ℝ) ≤ ((-536863657/800000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9776871/20000000 : ℚ)) (a := (-143142555869/200000000000 : ℚ))
      (b := (-536863657/800000000 : ℚ)) (t := (152769282043/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_21 :
    Real.log 2 * nodeT 31 * nodeT 21 ≤
      Real.binEntropy (nodeX 31 * nodeX 21 + nodeF 31 * nodeF 21) := by
  have hp : Real.log ((197960549/400000000 : ℚ) : ℝ) ≤ ((-703396783737/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((202039451/400000000 : ℚ) : ℝ) ≤ ((-85375195849/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (197960549/400000000 : ℚ)) (a := (-703396783737/1000000000000 : ℚ))
      (b := (-85375195849/125000000000 : ℚ)) (t := (385834193783/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_22 :
    Real.log 2 * nodeT 31 * nodeT 22 ≤
      Real.binEntropy (nodeX 31 * nodeX 22 + nodeF 31 * nodeF 22) := by
  have hp : Real.log ((496112937/1000000000 : ℚ) : ℝ) ≤ ((-43809480163/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((503887063/1000000000 : ℚ) : ℝ) ≤ ((-342701558683/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (496112937/1000000000 : ℚ)) (a := (-43809480163/62500000000 : ℚ))
      (b := (-342701558683/500000000000 : ℚ)) (t := (386452115073/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_23 :
    Real.log 2 * nodeT 31 * nodeT 23 ≤
      Real.binEntropy (nodeX 31 * nodeX 23 + nodeF 31 * nodeF 23) := by
  have hp : Real.log ((249268033/500000000 : ℚ) : ℝ) ≤ ((-696079343147/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((250731967/500000000 : ℚ) : ℝ) ≤ ((-345111795207/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (249268033/500000000 : ℚ)) (a := (-696079343147/1000000000000 : ℚ))
      (b := (-345111795207/500000000000 : ℚ)) (t := (96883418157/97656250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_24 :
    Real.log 2 * nodeT 31 * nodeT 24 ≤
      Real.binEntropy (nodeX 31 * nodeX 24 + nodeF 31 * nodeF 24) := by
  have hp : Real.log ((100191839/200000000 : ℚ) : ℝ) ≤ ((-691230628317/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((99808161/200000000 : ℚ) : ℝ) ≤ ((-695067413023/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (100191839/200000000 : ℚ)) (a := (-691230628317/1000000000000 : ℚ))
      (b := (-695067413023/1000000000000 : ℚ)) (t := (776869784943/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_25 :
    Real.log 2 * nodeT 31 * nodeT 25 ≤
      Real.binEntropy (nodeX 31 * nodeX 25 + nodeF 31 * nodeF 25) := by
  have hp : Real.log ((125845581/250000000 : ℚ) : ℝ) ≤ ((-171601327531/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((124154419/250000000 : ℚ) : ℝ) ≤ ((-699934812499/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (125845581/250000000 : ℚ)) (a := (-171601327531/250000000000 : ℚ))
      (b := (-699934812499/1000000000000 : ℚ)) (t := (389142533433/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_26 :
    Real.log 2 * nodeT 31 * nodeT 26 ≤
      Real.binEntropy (nodeX 31 * nodeX 26 + nodeF 31 * nodeF 26) := by
  have hp : Real.log ((505805453/1000000000 : ℚ) : ℝ) ≤ ((-34080158193/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((494194547/1000000000 : ℚ) : ℝ) ≤ ((-704826019479/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (505805453/1000000000 : ℚ)) (a := (-34080158193/50000000000 : ℚ))
      (b := (-704826019479/1000000000000 : ℚ)) (t := (389701084283/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_27 :
    Real.log 2 * nodeT 31 * nodeT 27 ≤
      Real.binEntropy (nodeX 31 * nodeX 27 + nodeF 31 * nodeF 27) := by
  have hp : Real.log ((202806807/400000000 : ℚ) : ℝ) ≤ ((-339605355431/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((197193193/400000000 : ℚ) : ℝ) ≤ ((-707280623787/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (202806807/400000000 : ℚ)) (a := (-339605355431/500000000000 : ℚ))
      (b := (-707280623787/1000000000000 : ℚ)) (t := (779861977/781250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_28 :
    Real.log 2 * nodeT 31 * nodeT 28 ≤
      Real.binEntropy (nodeX 31 * nodeX 28 + nodeF 31 * nodeF 28) := by
  have hp : Real.log ((254114291/500000000 : ℚ) : ℝ) ≤ ((-676823968037/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((245885709/500000000 : ℚ) : ℝ) ≤ ((-354870634003/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (254114291/500000000 : ℚ)) (a := (-676823968037/1000000000000 : ℚ))
      (b := (-354870634003/500000000000 : ℚ)) (t := (390113865079/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_29 :
    Real.log 2 * nodeT 31 * nodeT 29 ≤
      Real.binEntropy (nodeX 31 * nodeX 29 + nodeF 31 * nodeF 29) := by
  have hp : Real.log ((510651711/1000000000 : ℚ) : ℝ) ≤ ((-672067504329/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((489348289/1000000000 : ℚ) : ℝ) ≤ ((-178670198897/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (510651711/1000000000 : ℚ)) (a := (-672067504329/1000000000000 : ℚ))
      (b := (-178670198897/250000000000 : ℚ)) (t := (78079393667/78125000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_30 :
    Real.log 2 * nodeT 31 * nodeT 30 ≤
      Real.binEntropy (nodeX 31 * nodeX 30 + nodeF 31 * nodeF 30) := by
  have hp : Real.log ((50937778297821/100000000000000 : ℚ) : ℝ) ≤ ((-674565331483/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49062221702179/100000000000000 : ℚ) : ℝ) ≤ ((-71208086277/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50937778297821/100000000000000 : ℚ)) (a := (-674565331483/1000000000000 : ℚ))
      (b := (-71208086277/100000000000 : ℚ)) (t := (390513053169/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_31_31 :
    Real.log 2 * nodeT 31 * nodeT 31 ≤
      Real.binEntropy (nodeX 31 * nodeX 31 + nodeF 31 * nodeF 31) := by
  have hp : Real.log ((50729380350641/100000000000000 : ℚ) : ℝ) ≤ ((-339332474567/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49270619649359/100000000000000 : ℚ) : ℝ) ≤ ((-353921116451/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50729380350641/100000000000000 : ℚ)) (a := (-339332474567/500000000000 : ℚ))
      (b := (-353921116451/500000000000 : ℚ)) (t := (6102578161/6103515625 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_31 (j : ℕ) (hj : j ≤ 31) :
    Real.log 2 * nodeT 31 * nodeT j ≤
      Real.binEntropy (nodeX 31 * nodeX j + nodeF 31 * nodeF j) := by
  interval_cases j
  · exact pair_31_00
  · exact pair_31_01
  · exact pair_31_02
  · exact pair_31_03
  · exact pair_31_04
  · exact pair_31_05
  · exact pair_31_06
  · exact pair_31_07
  · exact pair_31_08
  · exact pair_31_09
  · exact pair_31_10
  · exact pair_31_11
  · exact pair_31_12
  · exact pair_31_13
  · exact pair_31_14
  · exact pair_31_15
  · exact pair_31_16
  · exact pair_31_17
  · exact pair_31_18
  · exact pair_31_19
  · exact pair_31_20
  · exact pair_31_21
  · exact pair_31_22
  · exact pair_31_23
  · exact pair_31_24
  · exact pair_31_25
  · exact pair_31_26
  · exact pair_31_27
  · exact pair_31_28
  · exact pair_31_29
  · exact pair_31_30
  · exact pair_31_31

end Frankl.Certificate
