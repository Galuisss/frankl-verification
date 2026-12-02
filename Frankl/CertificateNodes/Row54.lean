import Frankl.CertificateNodes.Row52

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_54_00 :
    Real.log 2 * nodeT 54 * nodeT 0 ≤
      Real.binEntropy (nodeX 54 * nodeX 0 + nodeF 54 * nodeF 0) := by
  have h : 0 ≤ nodeX 54 * nodeX 0 + nodeF 54 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 54 * nodeX 0 + nodeF 54 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_54_01 :
    Real.log 2 * nodeT 54 * nodeT 1 ≤
      Real.binEntropy (nodeX 54 * nodeX 1 + nodeF 54 * nodeF 1) := by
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
      (b := (-22756987119/1000000000000 : ℚ)) (t := (246479322881/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_02 :
    Real.log 2 * nodeT 54 * nodeT 2 ≤
      Real.binEntropy (nodeX 54 * nodeX 2 + nodeF 54 * nodeF 2) := by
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
      (b := (-23021969249/500000000000 : ℚ)) (t := (139441851461/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_03 :
    Real.log 2 * nodeT 54 * nodeT 3 ≤
      Real.binEntropy (nodeX 54 * nodeX 3 + nodeF 54 * nodeF 3) := by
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
      (b := (-69886127461/1000000000000 : ℚ)) (t := (2498202655531/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_04 :
    Real.log 2 * nodeT 54 * nodeT 4 ≤
      Real.binEntropy (nodeX 54 * nodeX 4 + nodeF 54 * nodeF 4) := by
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
      (b := (-23577669867/250000000000 : ℚ)) (t := (15749324361881/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_05 :
    Real.log 2 * nodeT 54 * nodeT 5 ≤
      Real.binEntropy (nodeX 54 * nodeX 5 + nodeF 54 * nodeF 5) := by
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
      (b := (-119346757629/1000000000000 : ℚ)) (t := (2344631522827/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_06 :
    Real.log 2 * nodeT 54 * nodeT 6 ≤
      Real.binEntropy (nodeX 54 * nodeX 6 + nodeF 54 * nodeF 6) := by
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
      (b := (-145025772047/1000000000000 : ℚ)) (t := (10773958027987/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_07 :
    Real.log 2 * nodeT 54 * nodeT 7 ≤
      Real.binEntropy (nodeX 54 * nodeX 7 + nodeF 54 * nodeF 7) := by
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
      (b := (-10711351047/62500000000 : ℚ)) (t := (24143323476239/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_08 :
    Real.log 2 * nodeT 54 * nodeT 8 ≤
      Real.binEntropy (nodeX 54 * nodeX 8 + nodeF 54 * nodeF 8) := by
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
      (b := (-1240318367/6250000000 : ℚ)) (t := (26457242447603/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_09 :
    Real.log 2 * nodeT 54 * nodeT 9 ≤
      Real.binEntropy (nodeX 54 * nodeX 9 + nodeF 54 * nodeF 9) := by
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
      (b := (-1414209027/6250000000 : ℚ)) (t := (56774927820809/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_10 :
    Real.log 2 * nodeT 54 * nodeT 10 ≤
      Real.binEntropy (nodeX 54 * nodeX 10 + nodeF 54 * nodeF 10) := by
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
      (b := (-2039137997/8000000000 : ℚ)) (t := (30157405553913/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_11 :
    Real.log 2 * nodeT 54 * nodeT 11 ≤
      Real.binEntropy (nodeX 54 * nodeX 11 + nodeF 54 * nodeF 11) := by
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
      (b := (-71088570589/250000000000 : ℚ)) (t := (63559344677147/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_12 :
    Real.log 2 * nodeT 54 * nodeT 12 ≤
      Real.binEntropy (nodeX 54 * nodeX 12 + nodeF 54 * nodeF 12) := by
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
      (b := (-78677686209/250000000000 : ℚ)) (t := (66528838847097/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_13 :
    Real.log 2 * nodeT 54 * nodeT 13 ≤
      Real.binEntropy (nodeX 54 * nodeX 13 + nodeF 54 * nodeF 13) := by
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
      (b := (-346017649461/1000000000000 : ℚ)) (t := (34619946819337/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_14 :
    Real.log 2 * nodeT 54 * nodeT 14 ≤
      Real.binEntropy (nodeX 54 * nodeX 14 + nodeF 54 * nodeF 14) := by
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
      (b := (-94584110179/250000000000 : ℚ)) (t := (35853122344919/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_15 :
    Real.log 2 * nodeT 54 * nodeT 15 ≤
      Real.binEntropy (nodeX 54 * nodeX 15 + nodeF 54 * nodeF 15) := by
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
      (b := (-205867360559/500000000000 : ℚ)) (t := (73939349532741/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_16 :
    Real.log 2 * nodeT 54 * nodeT 16 ≤
      Real.binEntropy (nodeX 54 * nodeX 16 + nodeF 54 * nodeF 16) := by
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
      (b := (-3570296821/8000000000 : ℚ)) (t := (15189764622791/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_17 :
    Real.log 2 * nodeT 54 * nodeT 17 ≤
      Real.binEntropy (nodeX 54 * nodeX 17 + nodeF 54 * nodeF 17) := by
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
      (b := (-482076210477/1000000000000 : ℚ)) (t := (77742781185421/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_18 :
    Real.log 2 * nodeT 54 * nodeT 18 ≤
      Real.binEntropy (nodeX 54 * nodeX 18 + nodeF 54 * nodeF 18) := by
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
      (b := (-519193873433/1000000000000 : ℚ)) (t := (19832008234599/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_19 :
    Real.log 2 * nodeT 54 * nodeT 19 ≤
      Real.binEntropy (nodeX 54 * nodeX 19 + nodeF 54 * nodeF 19) := by
  have hp : Real.log ((171/400 : ℚ) : ℝ) ≤ ((-424900495301/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((229/400 : ℚ) : ℝ) ≤ ((-11154850871/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (171/400 : ℚ)) (a := (-424900495301/500000000000 : ℚ))
      (b := (-11154850871/20000000000 : ℚ)) (t := (16142063102869/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_20 :
    Real.log 2 * nodeT 54 * nodeT 20 ≤
      Real.binEntropy (nodeX 54 * nodeX 20 + nodeF 54 * nodeF 20) := by
  have hp : Real.log ((9/20 : ℚ) : ℝ) ≤ ((-399253848107/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11/20 : ℚ) : ℝ) ≤ ((-37364812547/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/20 : ℚ)) (a := (-399253848107/500000000000 : ℚ))
      (b := (-37364812547/62500000000 : ℚ)) (t := (16378885602233/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_21 :
    Real.log 2 * nodeT 54 * nodeT 21 ≤
      Real.binEntropy (nodeX 54 * nodeX 21 + nodeF 54 * nodeF 21) := by
  have hp : Real.log ((189/400 : ℚ) : ℝ) ≤ ((-149943506409/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((211/400 : ℚ) : ℝ) ≤ ((-159901603407/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (189/400 : ℚ)) (a := (-149943506409/200000000000 : ℚ))
      (b := (-159901603407/250000000000 : ℚ)) (t := (41366523668173/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_22 :
    Real.log 2 * nodeT 54 * nodeT 22 ≤
      Real.binEntropy (nodeX 54 * nodeX 22 + nodeF 54 * nodeF 22) := by
  have hp : Real.log ((477/1000 : ℚ) : ℝ) ≤ ((-74023878809/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((523/1000 : ℚ) : ℝ) ≤ ((-324086907457/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (477/1000 : ℚ)) (a := (-74023878809/100000000000 : ℚ))
      (b := (-324086907457/500000000000 : ℚ)) (t := (41432772995163/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_23 :
    Real.log 2 * nodeT 54 * nodeT 23 ≤
      Real.binEntropy (nodeX 54 * nodeX 23 + nodeF 54 * nodeF 23) := by
  have hp : Real.log ((243/500 : ℚ) : ℝ) ≤ ((-360773327539/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((257/500 : ℚ) : ℝ) ≤ ((-665532013523/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (243/500 : ℚ)) (a := (-360773327539/500000000000 : ℚ))
      (b := (-665532013523/1000000000000 : ℚ)) (t := (10387182563967/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_24 :
    Real.log 2 * nodeT 54 * nodeT 24 ≤
      Real.binEntropy (nodeX 54 * nodeX 24 + nodeF 54 * nodeF 24) := by
  have hp : Real.log ((99/200 : ℚ) : ℝ) ≤ ((-70319751641/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((101/200 : ℚ) : ℝ) ≤ ((-683196849703/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (99/200 : ℚ)) (a := (-70319751641/100000000000 : ℚ))
      (b := (-683196849703/1000000000000 : ℚ)) (t := (83290705862133/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_25 :
    Real.log 2 * nodeT 54 * nodeT 25 ≤
      Real.binEntropy (nodeX 54 * nodeX 25 + nodeF 54 * nodeF 25) := by
  have hp : Real.log ((63/125 : ℚ) : ℝ) ≤ ((-685179010907/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((62/125 : ℚ) : ℝ) ≤ ((-350589676127/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (63/125 : ℚ)) (a := (-685179010907/1000000000000 : ℚ))
      (b := (-350589676127/500000000000 : ℚ)) (t := (41721221392323/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_26 :
    Real.log 2 * nodeT 54 * nodeT 26 ≤
      Real.binEntropy (nodeX 54 * nodeX 26 + nodeF 54 * nodeF 26) := by
  have hp : Real.log ((513/1000 : ℚ) : ℝ) ≤ ((-41717464613/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((487/1000 : ℚ) : ℝ) ≤ ((-89936394487/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (513/1000 : ℚ)) (a := (-41717464613/62500000000 : ℚ))
      (b := (-89936394487/125000000000 : ℚ)) (t := (41781105423673/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_27 :
    Real.log 2 * nodeT 54 * nodeT 27 ≤
      Real.binEntropy (nodeX 54 * nodeX 27 + nodeF 54 * nodeF 27) := by
  have hp : Real.log ((207/400 : ℚ) : ℝ) ≤ ((-658745753839/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((193/400 : ℚ) : ℝ) ≤ ((-3643871791/5000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (207/400 : ℚ)) (a := (-658745753839/1000000000000 : ℚ))
      (b := (-3643871791/5000000000 : ℚ)) (t := (83611508387/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_28 :
    Real.log 2 * nodeT 54 * nodeT 28 ≤
      Real.binEntropy (nodeX 54 * nodeX 28 + nodeF 54 * nodeF 28) := by
  have hp : Real.log ((261/500 : ℚ) : ℝ) ≤ ((-81260961387/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((239/500 : ℚ) : ℝ) ≤ ((-738144546487/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (261/500 : ℚ)) (a := (-81260961387/125000000000 : ℚ))
      (b := (-738144546487/1000000000000 : ℚ)) (t := (41825360979149/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_29 :
    Real.log 2 * nodeT 54 * nodeT 29 ≤
      Real.binEntropy (nodeX 54 * nodeX 29 + nodeF 54 * nodeF 29) := by
  have hp : Real.log ((531/1000 : ℚ) : ℝ) ≤ ((-632993257737/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((469/1000 : ℚ) : ℝ) ≤ ((-189288127633/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (531/1000 : ℚ)) (a := (-632993257737/1000000000000 : ℚ))
      (b := (-189288127633/250000000000 : ℚ)) (t := (8371142677777/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_30 :
    Real.log 2 * nodeT 54 * nodeT 30 ≤
      Real.binEntropy (nodeX 54 * nodeX 30 + nodeF 54 * nodeF 30) := by
  have hp : Real.log ((27/50 : ℚ) : ℝ) ≤ ((-30809306971/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23/50 : ℚ) : ℝ) ≤ ((-155305757899/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27/50 : ℚ)) (a := (-30809306971/50000000000 : ℚ))
      (b := (-155305757899/200000000000 : ℚ)) (t := (41868159216939/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_31 :
    Real.log 2 * nodeT 54 * nodeT 31 ≤
      Real.binEntropy (nodeX 54 * nodeX 31 + nodeF 54 * nodeF 31) := by
  have hp : Real.log ((549/1000 : ℚ) : ℝ) ≤ ((-599656837469/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((451/1000 : ℚ) : ℝ) ≤ ((-199071984869/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (549/1000 : ℚ)) (a := (-599656837469/1000000000000 : ℚ))
      (b := (-199071984869/250000000000 : ℚ)) (t := (654277013291/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_32 :
    Real.log 2 * nodeT 54 * nodeT 32 ≤
      Real.binEntropy (nodeX 54 * nodeX 32 + nodeF 54 * nodeF 32) := by
  have hp : Real.log ((279/500 : ℚ) : ℝ) ≤ ((-583396316597/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((221/500 : ℚ) : ℝ) ≤ ((-816445396901/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (279/500 : ℚ)) (a := (-583396316597/1000000000000 : ℚ))
      (b := (-816445396901/1000000000000 : ℚ)) (t := (418761074611/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_33 :
    Real.log 2 * nodeT 54 * nodeT 33 ≤
      Real.binEntropy (nodeX 54 * nodeX 33 + nodeF 54 * nodeF 33) := by
  have hp : Real.log ((9/16 : ℚ) : ℝ) ≤ ((-5753641449/10000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((7/16 : ℚ) : ℝ) ≤ ((-826678573181/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/16 : ℚ)) (a := (-5753641449/10000000000 : ℚ))
      (b := (-826678573181/1000000000000 : ℚ)) (t := (41876601609051/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_34 :
    Real.log 2 * nodeT 54 * nodeT 34 ≤
      Real.binEntropy (nodeX 54 * nodeX 34 + nodeF 54 * nodeF 34) := by
  have hp : Real.log ((567/1000 : ℚ) : ℝ) ≤ ((-567395975251/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((433/1000 : ℚ) : ℝ) ≤ ((-6539199617/7812500000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (567/1000 : ℚ)) (a := (-567395975251/1000000000000 : ℚ))
      (b := (-6539199617/7812500000 : ℚ)) (t := (41876836119943/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_35 :
    Real.log 2 * nodeT 54 * nodeT 35 ≤
      Real.binEntropy (nodeX 54 * nodeX 35 + nodeF 54 * nodeF 35) := by
  have hp : Real.log ((72/125 : ℚ) : ℝ) ≤ ((-551647618283/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((53/125 : ℚ) : ℝ) ≤ ((-858021823747/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (72/125 : ℚ)) (a := (-551647618283/1000000000000 : ℚ))
      (b := (-858021823747/1000000000000 : ℚ)) (t := (83753881624611/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_36 :
    Real.log 2 * nodeT 54 * nodeT 36 ≤
      Real.binEntropy (nodeX 54 * nodeX 36 + nodeF 54 * nodeF 36) := by
  have hp : Real.log ((117/200 : ℚ) : ℝ) ≤ ((-536143431747/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((83/200 : ℚ) : ℝ) ≤ ((-219869189687/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (117/200 : ℚ)) (a := (-536143431747/1000000000000 : ℚ))
      (b := (-219869189687/250000000000 : ℚ)) (t := (83753881624611/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_37 :
    Real.log 2 * nodeT 54 * nodeT 37 ≤
      Real.binEntropy (nodeX 54 * nodeX 37 + nodeF 54 * nodeF 37) := by
  have hp : Real.log ((297/500 : ℚ) : ℝ) ≤ ((-8138686869/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((203/500 : ℚ) : ℝ) ≤ ((-901402119377/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (297/500 : ℚ)) (a := (-8138686869/15625000000 : ℚ))
      (b := (-901402119377/1000000000000 : ℚ)) (t := (41876836119943/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_38 :
    Real.log 2 * nodeT 54 * nodeT 38 ≤
      Real.binEntropy (nodeX 54 * nodeX 38 + nodeF 54 * nodeF 38) := by
  have hp : Real.log ((603/1000 : ℚ) : ℝ) ≤ ((-505838082251/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((397/1000 : ℚ) : ℝ) ≤ ((-923818998291/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (603/1000 : ℚ)) (a := (-505838082251/1000000000000 : ℚ))
      (b := (-923818998291/1000000000000 : ℚ)) (t := (418761074611/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_39 :
    Real.log 2 * nodeT 54 * nodeT 39 ≤
      Real.binEntropy (nodeX 54 * nodeX 39 + nodeF 54 * nodeF 39) := by
  have hp : Real.log ((243/400 : ℚ) : ℝ) ≤ ((-124600775941/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((157/400 : ℚ) : ℝ) ≤ ((-233804685439/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (243/400 : ℚ)) (a := (-124600775941/250000000000 : ℚ))
      (b := (-233804685439/250000000000 : ℚ)) (t := (16750082842713/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_40 :
    Real.log 2 * nodeT 54 * nodeT 40 ≤
      Real.binEntropy (nodeX 54 * nodeX 40 + nodeF 54 * nodeF 40) := by
  have hp : Real.log ((153/250 : ℚ) : ℝ) ≤ ((-245511498233/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((97/250 : ℚ) : ℝ) ≤ ((-189349987871/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (153/250 : ℚ)) (a := (-245511498233/500000000000 : ℚ))
      (b := (-189349987871/200000000000 : ℚ)) (t := (654277013291/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_41 :
    Real.log 2 * nodeT 54 * nodeT 41 ≤
      Real.binEntropy (nodeX 54 * nodeX 41 + nodeF 54 * nodeF 41) := by
  have hp : Real.log ((621/1000 : ℚ) : ℝ) ≤ ((-95284839409/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((379/1000 : ℚ) : ℝ) ≤ ((-121277384237/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (621/1000 : ℚ)) (a := (-95284839409/200000000000 : ℚ))
      (b := (-121277384237/125000000000 : ℚ)) (t := (41868159216939/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_42 :
    Real.log 2 * nodeT 54 * nodeT 42 ≤
      Real.binEntropy (nodeX 54 * nodeX 42 + nodeF 54 * nodeF 42) := by
  have hp : Real.log ((63/100 : ℚ) : ℝ) ≤ ((-462035459593/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((37/100 : ℚ) : ℝ) ≤ ((-49712613667/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (63/100 : ℚ)) (a := (-462035459593/1000000000000 : ℚ))
      (b := (-49712613667/50000000000 : ℚ)) (t := (83714668053313/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_43 :
    Real.log 2 * nodeT 54 * nodeT 43 ≤
      Real.binEntropy (nodeX 54 * nodeX 43 + nodeF 54 * nodeF 43) := by
  have hp : Real.log ((639/1000 : ℚ) : ℝ) ≤ ((-447850824601/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((361/1000 : ℚ) : ℝ) ≤ ((-509438660323/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (639/1000 : ℚ)) (a := (-447850824601/1000000000000 : ℚ))
      (b := (-509438660323/500000000000 : ℚ)) (t := (41838677847659/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_44 :
    Real.log 2 * nodeT 54 * nodeT 44 ≤
      Real.binEntropy (nodeX 54 * nodeX 44 + nodeF 54 * nodeF 44) := by
  have hp : Real.log ((81/125 : ℚ) : ℝ) ≤ ((-216932291313/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((44/125 : ℚ) : ℝ) ≤ ((-1044124103381/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (81/125 : ℚ)) (a := (-216932291313/500000000000 : ℚ))
      (b := (-1044124103381/1000000000000 : ℚ)) (t := (83618133319699/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_45 :
    Real.log 2 * nodeT 54 * nodeT 45 ≤
      Real.binEntropy (nodeX 54 * nodeX 45 + nodeF 54 * nodeF 45) := by
  have hp : Real.log ((261/400 : ℚ) : ℝ) ≤ ((-213472069891/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((139/400 : ℚ) : ℝ) ≤ ((-528495306987/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (261/400 : ℚ)) (a := (-213472069891/500000000000 : ℚ))
      (b := (-528495306987/500000000000 : ℚ)) (t := (652953701829/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_46 :
    Real.log 2 * nodeT 54 * nodeT 46 ≤
      Real.binEntropy (nodeX 54 * nodeX 46 + nodeF 54 * nodeF 46) := by
  have hp : Real.log ((657/1000 : ℚ) : ℝ) ≤ ((-210035630247/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((343/1000 : ℚ) : ℝ) ≤ ((-1070024831813/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (657/1000 : ℚ)) (a := (-210035630247/500000000000 : ℚ))
      (b := (-1070024831813/1000000000000 : ℚ)) (t := (5220606099203/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_47 :
    Real.log 2 * nodeT 54 * nodeT 47 ≤
      Real.binEntropy (nodeX 54 * nodeX 47 + nodeF 54 * nodeF 47) := by
  have hp : Real.log ((333/500 : ℚ) : ℝ) ≤ ((-203232804219/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((167/500 : ℚ) : ℝ) ≤ ((-548307143001/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (333/500 : ℚ)) (a := (-203232804219/500000000000 : ℚ))
      (b := (-548307143001/500000000000 : ℚ)) (t := (20850891057227/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_48 :
    Real.log 2 * nodeT 54 * nodeT 48 ≤
      Real.binEntropy (nodeX 54 * nodeX 48 + nodeF 54 * nodeF 48) := by
  have hp : Real.log ((27/40 : ℚ) : ℝ) ≤ ((-196521294053/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((13/40 : ℚ) : ℝ) ≤ ((-1123930096649/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27/40 : ℚ)) (a := (-196521294053/500000000000 : ℚ))
      (b := (-1123930096649/1000000000000 : ℚ)) (t := (16646010258999/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_49 :
    Real.log 2 * nodeT 54 * nodeT 49 ≤
      Real.binEntropy (nodeX 54 * nodeX 49 + nodeF 54 * nodeF 49) := by
  have hp : Real.log ((279/400 : ℚ) : ℝ) ≤ ((-360252765283/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((121/400 : ℚ) : ℝ) ≤ ((-298918500377/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (279/400 : ℚ)) (a := (-360252765283/1000000000000 : ℚ))
      (b := (-298918500377/250000000000 : ℚ)) (t := (4125641242899/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_50 :
    Real.log 2 * nodeT 54 * nodeT 50 ≤
      Real.binEntropy (nodeX 54 * nodeX 50 + nodeF 54 * nodeF 50) := by
  have hp : Real.log ((18/25 : ℚ) : ℝ) ≤ ((-328504066969/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((7/25 : ℚ) : ℝ) ≤ ((-1272965675809/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (18/25 : ℚ)) (a := (-328504066969/1000000000000 : ℚ))
      (b := (-1272965675809/1000000000000 : ℚ)) (t := (81318217998743/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_51 :
    Real.log 2 * nodeT 54 * nodeT 51 ≤
      Real.binEntropy (nodeX 54 * nodeX 51 + nodeF 54 * nodeF 51) := by
  have hp : Real.log ((297/400 : ℚ) : ℝ) ≤ ((-148866204151/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((103/400 : ℚ) : ℝ) ≤ ((-10853884471/8000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (297/400 : ℚ)) (a := (-148866204151/500000000000 : ℚ))
      (b := (-10853884471/8000000000 : ℚ)) (t := (19904773614231/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_52 :
    Real.log 2 * nodeT 54 * nodeT 52 ≤
      Real.binEntropy (nodeX 54 * nodeX 52 + nodeF 54 * nodeF 52) := by
  have hp : Real.log ((153/200 : ℚ) : ℝ) ≤ ((-8371232661/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((47/200 : ℚ) : ℝ) ≤ ((-724084882417/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (153/200 : ℚ)) (a := (-8371232661/31250000000 : ℚ))
      (b := (-724084882417/500000000000 : ℚ)) (t := (77309053290667/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_53 :
    Real.log 2 * nodeT 54 * nodeT 53 ≤
      Real.binEntropy (nodeX 54 * nodeX 53 + nodeF 54 * nodeF 53) := by
  have hp : Real.log ((63/80 : ℚ) : ℝ) ≤ ((-238891908279/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((17/80 : ℚ) : ℝ) ≤ ((-774406645307/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (63/80 : ℚ)) (a := (-238891908279/1000000000000 : ℚ))
      (b := (-774406645307/500000000000 : ℚ)) (t := (74232605403187/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_54_54 :
    Real.log 2 * nodeT 54 * nodeT 54 ≤
      Real.binEntropy (nodeX 54 * nodeX 54 + nodeF 54 * nodeF 54) := by
  have hp : Real.log ((81/100 : ℚ) : ℝ) ≤ ((-13170064457/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((19/100 : ℚ) : ℝ) ≤ ((-830365603409/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (81/100 : ℚ)) (a := (-13170064457/62500000000 : ℚ))
      (b := (-830365603409/500000000000 : ℚ)) (t := (70147140901321/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_54 (j : ℕ) (hj : j ≤ 54) :
    Real.log 2 * nodeT 54 * nodeT j ≤
      Real.binEntropy (nodeX 54 * nodeX j + nodeF 54 * nodeF j) := by
  interval_cases j
  · exact pair_54_00
  · exact pair_54_01
  · exact pair_54_02
  · exact pair_54_03
  · exact pair_54_04
  · exact pair_54_05
  · exact pair_54_06
  · exact pair_54_07
  · exact pair_54_08
  · exact pair_54_09
  · exact pair_54_10
  · exact pair_54_11
  · exact pair_54_12
  · exact pair_54_13
  · exact pair_54_14
  · exact pair_54_15
  · exact pair_54_16
  · exact pair_54_17
  · exact pair_54_18
  · exact pair_54_19
  · exact pair_54_20
  · exact pair_54_21
  · exact pair_54_22
  · exact pair_54_23
  · exact pair_54_24
  · exact pair_54_25
  · exact pair_54_26
  · exact pair_54_27
  · exact pair_54_28
  · exact pair_54_29
  · exact pair_54_30
  · exact pair_54_31
  · exact pair_54_32
  · exact pair_54_33
  · exact pair_54_34
  · exact pair_54_35
  · exact pair_54_36
  · exact pair_54_37
  · exact pair_54_38
  · exact pair_54_39
  · exact pair_54_40
  · exact pair_54_41
  · exact pair_54_42
  · exact pair_54_43
  · exact pair_54_44
  · exact pair_54_45
  · exact pair_54_46
  · exact pair_54_47
  · exact pair_54_48
  · exact pair_54_49
  · exact pair_54_50
  · exact pair_54_51
  · exact pair_54_52
  · exact pair_54_53
  · exact pair_54_54

end Frankl.Certificate
