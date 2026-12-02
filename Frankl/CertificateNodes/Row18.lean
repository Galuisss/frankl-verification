import Frankl.CertificateNodes.Row16

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_18_00 :
    Real.log 2 * nodeT 18 * nodeT 0 ≤
      Real.binEntropy (nodeX 18 * nodeX 0 + nodeF 18 * nodeF 0) := by
  have h : 0 ≤ nodeX 18 * nodeX 0 + nodeF 18 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 18 * nodeX 0 + nodeF 18 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_18_01 :
    Real.log 2 * nodeT 18 * nodeT 1 ≤
      Real.binEntropy (nodeX 18 * nodeX 1 + nodeF 18 * nodeF 1) := by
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
      (b := (-22756987119/1000000000000 : ℚ)) (t := (69684664239/625000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_02 :
    Real.log 2 * nodeT 18 * nodeT 2 ≤
      Real.binEntropy (nodeX 18 * nodeX 2 + nodeF 18 * nodeF 2) := by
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
      (b := (-23021969249/500000000000 : ℚ)) (t := (39423017259/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_03 :
    Real.log 2 * nodeT 18 * nodeT 3 ≤
      Real.binEntropy (nodeX 18 * nodeX 3 + nodeF 18 * nodeF 3) := by
  have hp : Real.log ((27/400 : ℚ) : ℝ) ≤ ((-26956276811/10000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((373/400 : ℚ) : ℝ) ≤ ((-69886127461/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27/400 : ℚ)) (a := (-26956276811/10000000000 : ℚ))
      (b := (-69886127461/1000000000000 : ℚ)) (t := (706292159589/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_04 :
    Real.log 2 * nodeT 18 * nodeT 4 ≤
      Real.binEntropy (nodeX 18 * nodeX 4 + nodeF 18 * nodeF 4) := by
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
      (b := (-23577669867/250000000000 : ℚ)) (t := (4452650905239/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_05 :
    Real.log 2 * nodeT 18 * nodeT 5 ≤
      Real.binEntropy (nodeX 18 * nodeX 5 + nodeF 18 * nodeF 5) := by
  have hp : Real.log ((9/80 : ℚ) : ℝ) ≤ ((-1092401028667/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((71/80 : ℚ) : ℝ) ≤ ((-119346757629/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/80 : ℚ)) (a := (-1092401028667/500000000000 : ℚ))
      (b := (-119346757629/1000000000000 : ℚ)) (t := (662874510213/1562500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_06 :
    Real.log 2 * nodeT 18 * nodeT 6 ≤
      Real.binEntropy (nodeX 18 * nodeX 6 + nodeF 18 * nodeF 6) := by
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
      (b := (-145025772047/1000000000000 : ℚ)) (t := (3046014728253/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_07 :
    Real.log 2 * nodeT 18 * nodeT 7 ≤
      Real.binEntropy (nodeX 18 * nodeX 7 + nodeF 18 * nodeF 7) := by
  have hp : Real.log ((63/400 : ℚ) : ℝ) ≤ ((-1848329820713/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((337/400 : ℚ) : ℝ) ≤ ((-10711351047/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (63/400 : ℚ)) (a := (-1848329820713/1000000000000 : ℚ))
      (b := (-10711351047/62500000000 : ℚ)) (t := (6825803359041/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_08 :
    Real.log 2 * nodeT 18 * nodeT 8 ≤
      Real.binEntropy (nodeX 18 * nodeX 8 + nodeF 18 * nodeF 8) := by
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
      (b := (-1240318367/6250000000 : ℚ)) (t := (7479994812957/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_09 :
    Real.log 2 * nodeT 18 * nodeT 9 ≤
      Real.binEntropy (nodeX 18 * nodeX 9 + nodeF 18 * nodeF 9) := by
  have hp : Real.log ((81/400 : ℚ) : ℝ) ≤ ((-99813462027/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((319/400 : ℚ) : ℝ) ≤ ((-1414209027/6250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (81/400 : ℚ)) (a := (-99813462027/62500000000 : ℚ))
      (b := (-1414209027/6250000000 : ℚ)) (t := (16051414520871/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_10 :
    Real.log 2 * nodeT 18 * nodeT 10 ≤
      Real.binEntropy (nodeX 18 * nodeX 10 + nodeF 18 * nodeF 10) := by
  have hp : Real.log ((9/40 : ℚ) : ℝ) ≤ ((-745827438387/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((31/40 : ℚ) : ℝ) ≤ ((-2039137997/8000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/40 : ℚ)) (a := (-745827438387/500000000000 : ℚ))
      (b := (-2039137997/8000000000 : ℚ)) (t := (8526105377847/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_11 :
    Real.log 2 * nodeT 18 * nodeT 11 ≤
      Real.binEntropy (nodeX 18 * nodeX 11 + nodeF 18 * nodeF 11) := by
  have hp : Real.log ((99/400 : ℚ) : ℝ) ≤ ((-139634469697/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((301/400 : ℚ) : ℝ) ≤ ((-71088570589/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (99/400 : ℚ)) (a := (-139634469697/100000000000 : ℚ))
      (b := (-71088570589/250000000000 : ℚ)) (t := (17969505682293/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_12 :
    Real.log 2 * nodeT 18 * nodeT 12 ≤
      Real.binEntropy (nodeX 18 * nodeX 12 + nodeF 18 * nodeF 12) := by
  have hp : Real.log ((27/100 : ℚ) : ℝ) ≤ ((-65466665999/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((73/100 : ℚ) : ℝ) ≤ ((-78677686209/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27/100 : ℚ)) (a := (-65466665999/50000000000 : ℚ))
      (b := (-78677686209/250000000000 : ℚ)) (t := (18809041436343/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_13 :
    Real.log 2 * nodeT 18 * nodeT 13 ≤
      Real.binEntropy (nodeX 18 * nodeX 13 + nodeF 18 * nodeF 13) := by
  have hp : Real.log ((117/400 : ℚ) : ℝ) ≤ ((-1229290612307/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((283/400 : ℚ) : ℝ) ≤ ((-346017649461/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (117/400 : ℚ)) (a := (-1229290612307/1000000000000 : ℚ))
      (b := (-346017649461/1000000000000 : ℚ)) (t := (9787755588903/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_14 :
    Real.log 2 * nodeT 18 * nodeT 14 ≤
      Real.binEntropy (nodeX 18 * nodeX 14 + nodeF 18 * nodeF 14) := by
  have hp : Real.log ((63/200 : ℚ) : ℝ) ≤ ((-1155182640153/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((137/200 : ℚ) : ℝ) ≤ ((-94584110179/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (63/200 : ℚ)) (a := (-1155182640153/1000000000000 : ℚ))
      (b := (-94584110179/250000000000 : ℚ)) (t := (10136399123961/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_15 :
    Real.log 2 * nodeT 18 * nodeT 15 ≤
      Real.binEntropy (nodeX 18 * nodeX 15 + nodeF 18 * nodeF 15) := by
  have hp : Real.log ((27/80 : ℚ) : ℝ) ≤ ((-543094884333/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((53/80 : ℚ) : ℝ) ≤ ((-205867360559/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27/80 : ℚ)) (a := (-543094884333/500000000000 : ℚ))
      (b := (-205867360559/500000000000 : ℚ)) (t := (20904141921579/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_16 :
    Real.log 2 * nodeT 18 * nodeT 16 ≤
      Real.binEntropy (nodeX 18 * nodeX 16 + nodeF 18 * nodeF 16) := by
  have hp : Real.log ((9/25 : ℚ) : ℝ) ≤ ((-127706405941/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((16/25 : ℚ) : ℝ) ≤ ((-3570296821/8000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/25 : ℚ)) (a := (-127706405941/125000000000 : ℚ))
      (b := (-3570296821/8000000000 : ℚ)) (t := (4294452107529/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_17 :
    Real.log 2 * nodeT 18 * nodeT 17 ≤
      Real.binEntropy (nodeX 18 * nodeX 17 + nodeF 18 * nodeF 17) := by
  have hp : Real.log ((153/400 : ℚ) : ℝ) ≤ ((-60064164107/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((247/400 : ℚ) : ℝ) ≤ ((-482076210477/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (153/400 : ℚ)) (a := (-60064164107/62500000000 : ℚ))
      (b := (-482076210477/1000000000000 : ℚ)) (t := (21979448582499/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_18_18 :
    Real.log 2 * nodeT 18 * nodeT 18 ≤
      Real.binEntropy (nodeX 18 * nodeX 18 + nodeF 18 * nodeF 18) := by
  have hp : Real.log ((81/200 : ℚ) : ℝ) ≤ ((-28245881621/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((119/200 : ℚ) : ℝ) ≤ ((-519193873433/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (81/200 : ℚ)) (a := (-28245881621/31250000000 : ℚ))
      (b := (-519193873433/1000000000000 : ℚ)) (t := (5606907787881/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_18 (j : ℕ) (hj : j ≤ 18) :
    Real.log 2 * nodeT 18 * nodeT j ≤
      Real.binEntropy (nodeX 18 * nodeX j + nodeF 18 * nodeF j) := by
  interval_cases j
  · exact pair_18_00
  · exact pair_18_01
  · exact pair_18_02
  · exact pair_18_03
  · exact pair_18_04
  · exact pair_18_05
  · exact pair_18_06
  · exact pair_18_07
  · exact pair_18_08
  · exact pair_18_09
  · exact pair_18_10
  · exact pair_18_11
  · exact pair_18_12
  · exact pair_18_13
  · exact pair_18_14
  · exact pair_18_15
  · exact pair_18_16
  · exact pair_18_17
  · exact pair_18_18

end Frankl.Certificate
