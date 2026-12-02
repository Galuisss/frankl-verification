import Frankl.CertificateNodes.Row33

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_35_00 :
    Real.log 2 * nodeT 35 * nodeT 0 ≤
      Real.binEntropy (nodeX 35 * nodeX 0 + nodeF 35 * nodeF 0) := by
  have h : 0 ≤ nodeX 35 * nodeX 0 + nodeF 35 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 35 * nodeX 0 + nodeF 35 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_35_01 :
    Real.log 2 * nodeT 35 * nodeT 1 ≤
      Real.binEntropy (nodeX 35 * nodeX 1 + nodeF 35 * nodeF 1) := by
  have hp : Real.log ((4704567/200000000 : ℚ) : ℝ) ≤ ((-1874891813749/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((195295433/200000000 : ℚ) : ℝ) ≤ ((-92984037/3906250000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4704567/200000000 : ℚ)) (a := (-1874891813749/500000000000 : ℚ))
      (b := (-92984037/3906250000 : ℚ)) (t := (294289970571/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_02 :
    Real.log 2 * nodeT 35 * nodeT 2 ≤
      Real.binEntropy (nodeX 35 * nodeX 2 + nodeF 35 * nodeF 2) := by
  have hp : Real.log ((4704567/100000000 : ℚ) : ℝ) ≤ ((-1528318223469/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((95295433/100000000 : ℚ) : ℝ) ≤ ((-48188298823/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4704567/100000000 : ℚ)) (a := (-1528318223469/500000000000 : ℚ))
      (b := (-48188298823/1000000000000 : ℚ)) (t := (166489983351/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_03 :
    Real.log 2 * nodeT 35 * nodeT 3 ≤
      Real.binEntropy (nodeX 35 * nodeX 3 + nodeF 35 * nodeF 3) := by
  have hp : Real.log ((14113701/200000000 : ℚ) : ℝ) ≤ ((-265117133883/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((185886299/200000000 : ℚ) : ℝ) ≤ ((-9147771931/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (14113701/200000000 : ℚ)) (a := (-265117133883/100000000000 : ℚ))
      (b := (-9147771931/125000000000 : ℚ)) (t := (2982789701721/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_04 :
    Real.log 2 * nodeT 35 * nodeT 4 ≤
      Real.binEntropy (nodeX 35 * nodeX 4 + nodeF 35 * nodeF 4) := by
  have hp : Real.log ((4704567/50000000 : ℚ) : ℝ) ≤ ((-1181744633189/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((45295433/50000000 : ℚ) : ℝ) ≤ ((-19763358959/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4704567/50000000 : ℚ)) (a := (-1181744633189/500000000000 : ℚ))
      (b := (-19763358959/200000000000 : ℚ)) (t := (18804288119571/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_05 :
    Real.log 2 * nodeT 35 * nodeT 5 ≤
      Real.binEntropy (nodeX 35 * nodeX 5 + nodeF 35 * nodeF 5) := by
  have hp : Real.log ((4704567/40000000 : ℚ) : ℝ) ≤ ((-267543214383/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((35295433/40000000 : ℚ) : ℝ) ≤ ((-7820367207/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4704567/40000000 : ℚ)) (a := (-267543214383/125000000000 : ℚ))
      (b := (-7820367207/62500000000 : ℚ)) (t := (2799429720057/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_06 :
    Real.log 2 * nodeT 35 * nodeT 6 ≤
      Real.binEntropy (nodeX 35 * nodeX 6 + nodeF 35 * nodeF 6) := by
  have hp : Real.log ((14113701/100000000 : ℚ) : ℝ) ≤ ((-195802415827/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((85886299/100000000 : ℚ) : ℝ) ≤ ((-76072934567/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (14113701/100000000 : ℚ)) (a := (-195802415827/100000000000 : ℚ))
      (b := (-76072934567/500000000000 : ℚ)) (t := (12863828713617/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_07 :
    Real.log 2 * nodeT 35 * nodeT 7 ≤
      Real.binEntropy (nodeX 35 * nodeX 7 + nodeF 35 * nodeF 7) := by
  have hp : Real.log ((32931969/200000000 : ℚ) : ℝ) ≤ ((-901936739221/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((167068031/200000000 : ℚ) : ℝ) ≤ ((-179916265823/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (32931969/200000000 : ℚ)) (a := (-901936739221/500000000000 : ℚ))
      (b := (-179916265823/1000000000000 : ℚ)) (t := (28826507117349/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_08 :
    Real.log 2 * nodeT 35 * nodeT 8 ≤
      Real.binEntropy (nodeX 35 * nodeX 8 + nodeF 35 * nodeF 8) := by
  have hp : Real.log ((4704567/25000000 : ℚ) : ℝ) ≤ ((-835171042909/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((20295433/25000000 : ℚ) : ℝ) ≤ ((-208479939497/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4704567/25000000 : ℚ)) (a := (-835171042909/500000000000 : ℚ))
      (b := (-208479939497/1000000000000 : ℚ)) (t := (31589266841073/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_09 :
    Real.log 2 * nodeT 35 * nodeT 9 ≤
      Real.binEntropy (nodeX 35 * nodeX 9 + nodeF 35 * nodeF 9) := by
  have hp : Real.log ((42341103/200000000 : ℚ) : ℝ) ≤ ((-776279525081/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((157658897/200000000 : ℚ) : ℝ) ≤ ((-47576709401/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (42341103/200000000 : ℚ)) (a := (-776279525081/500000000000 : ℚ))
      (b := (-47576709401/200000000000 : ℚ)) (t := (67787803221219/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_10 :
    Real.log 2 * nodeT 35 * nodeT 10 ≤
      Real.binEntropy (nodeX 35 * nodeX 10 + nodeF 35 * nodeF 10) := by
  have hp : Real.log ((4704567/20000000 : ℚ) : ℝ) ≤ ((-180899816813/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((15295433/20000000 : ℚ) : ℝ) ≤ ((-268177986443/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4704567/20000000 : ℚ)) (a := (-180899816813/125000000000 : ℚ))
      (b := (-268177986443/1000000000000 : ℚ)) (t := (36007166399283/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_11 :
    Real.log 2 * nodeT 35 * nodeT 11 ≤
      Real.binEntropy (nodeX 35 * nodeX 11 + nodeF 35 * nodeF 11) := by
  have hp : Real.log ((51750237/200000000 : ℚ) : ℝ) ≤ ((-1351888354699/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((148249763/200000000 : ℚ) : ℝ) ≤ ((-299418927319/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51750237/200000000 : ℚ)) (a := (-1351888354699/1000000000000 : ℚ))
      (b := (-299418927319/1000000000000 : ℚ)) (t := (75888222411177/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_12 :
    Real.log 2 * nodeT 35 * nodeT 12 ≤
      Real.binEntropy (nodeX 35 * nodeX 12 + nodeF 35 * nodeF 12) := by
  have hp : Real.log ((14113701/50000000 : ℚ) : ℝ) ≤ ((-126487697771/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((35886299/50000000 : ℚ) : ℝ) ≤ ((-331667426229/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (14113701/50000000 : ℚ)) (a := (-126487697771/100000000000 : ℚ))
      (b := (-331667426229/1000000000000 : ℚ)) (t := (79433722056627/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_13 :
    Real.log 2 * nodeT 35 * nodeT 13 ≤
      Real.binEntropy (nodeX 35 * nodeX 13 + nodeF 35 * nodeF 13) := by
  have hp : Real.log ((61159371/200000000 : ℚ) : ℝ) ≤ ((-296208567509/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((138840629/200000000 : ℚ) : ℝ) ≤ ((-364990645167/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (61159371/200000000 : ℚ)) (a := (-296208567509/250000000000 : ℚ))
      (b := (-364990645167/1000000000000 : ℚ)) (t := (41335325866467/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_14 :
    Real.log 2 * nodeT 35 * nodeT 14 ≤
      Real.binEntropy (nodeX 35 * nodeX 14 + nodeF 35 * nodeF 14) := by
  have hp : Real.log ((32931969/100000000 : ℚ) : ℝ) ≤ ((-1110726297883/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((67068031/100000000 : ℚ) : ℝ) ≤ ((-99865673423/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (32931969/100000000 : ℚ)) (a := (-1110726297883/1000000000000 : ℚ))
      (b := (-99865673423/250000000000 : ℚ)) (t := (42807705719229/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_15 :
    Real.log 2 * nodeT 35 * nodeT 15 ≤
      Real.binEntropy (nodeX 35 * nodeX 15 + nodeF 35 * nodeF 15) := by
  have hp : Real.log ((14113701/40000000 : ℚ) : ℝ) ≤ ((-260433356599/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25886299/40000000 : ℚ) : ℝ) ≤ ((-54395702689/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (14113701/40000000 : ℚ)) (a := (-260433356599/250000000000 : ℚ))
      (b := (-54395702689/125000000000 : ℚ)) (t := (88281681171831/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_16 :
    Real.log 2 * nodeT 35 * nodeT 16 ≤
      Real.binEntropy (nodeX 35 * nodeX 16 + nodeF 35 * nodeF 16) := by
  have hp : Real.log ((4704567/12500000 : ℚ) : ℝ) ≤ ((-488597452629/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((7795433/12500000 : ℚ) : ℝ) ≤ ((-472190594909/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4704567/12500000 : ℚ)) (a := (-488597452629/500000000000 : ℚ))
      (b := (-472190594909/1000000000000 : ℚ)) (t := (18136188186381/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_17 :
    Real.log 2 * nodeT 35 * nodeT 17 ≤
      Real.binEntropy (nodeX 35 * nodeX 17 + nodeF 35 * nodeF 17) := by
  have hp : Real.log ((79977639/200000000 : ℚ) : ℝ) ≤ ((-458285141721/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((120022361/200000000 : ℚ) : ℝ) ≤ ((-102127859891/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (79977639/200000000 : ℚ)) (a := (-458285141721/500000000000 : ℚ))
      (b := (-102127859891/200000000000 : ℚ)) (t := (92822880717711/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_18 :
    Real.log 2 * nodeT 35 * nodeT 18 ≤
      Real.binEntropy (nodeX 35 * nodeX 18 + nodeF 35 * nodeF 18) := by
  have hp : Real.log ((42341103/100000000 : ℚ) : ℝ) ≤ ((-429705934801/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((57658897/100000000 : ℚ) : ℝ) ≤ ((-68828202917/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (42341103/100000000 : ℚ)) (a := (-429705934801/500000000000 : ℚ))
      (b := (-68828202917/125000000000 : ℚ)) (t := (23678907632109/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_19 :
    Real.log 2 * nodeT 35 * nodeT 19 ≤
      Real.binEntropy (nodeX 35 * nodeX 19 + nodeF 35 * nodeF 19) := by
  have hp : Real.log ((89386773/200000000 : ℚ) : ℝ) ≤ ((-805344648331/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((110613227/200000000 : ℚ) : ℝ) ≤ ((-592277691479/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (89386773/200000000 : ℚ)) (a := (-805344648331/1000000000000 : ℚ))
      (b := (-592277691479/1000000000000 : ℚ)) (t := (19273208072679/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_20 :
    Real.log 2 * nodeT 35 * nodeT 20 ≤
      Real.binEntropy (nodeX 35 * nodeX 20 + nodeF 35 * nodeF 20) := by
  have hp : Real.log ((4704567/10000000 : ℚ) : ℝ) ≤ ((-94256419243/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((5295433/10000000 : ℚ) : ℝ) ≤ ((-635740342021/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4704567/10000000 : ℚ)) (a := (-94256419243/125000000000 : ℚ))
      (b := (-635740342021/1000000000000 : ℚ)) (t := (19555968044403/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_21 :
    Real.log 2 * nodeT 35 * nodeT 21 ≤
      Real.binEntropy (nodeX 35 * nodeX 21 + nodeF 35 * nodeF 21) := by
  have hp : Real.log ((95786773/200000000 : ℚ) : ℝ) ≤ ((-368096379997/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((104213227/200000000 : ℚ) : ℝ) ≤ ((-325939153351/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (95786773/200000000 : ℚ)) (a := (-368096379997/500000000000 : ℚ))
      (b := (-325939153351/500000000000 : ℚ)) (t := (49390565060943/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_22 :
    Real.log 2 * nodeT 35 * nodeT 22 ≤
      Real.binEntropy (nodeX 35 * nodeX 22 + nodeF 35 * nodeF 22) := by
  have hp : Real.log ((240314649/500000000 : ℚ) : ℝ) ≤ ((-183164749059/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((259685351/500000000 : ℚ) : ℝ) ≤ ((-327568694367/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (240314649/500000000 : ℚ)) (a := (-183164749059/250000000000 : ℚ))
      (b := (-327568694367/500000000000 : ℚ)) (t := (49469665053033/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_23 :
    Real.log 2 * nodeT 35 * nodeT 23 ≤
      Real.binEntropy (nodeX 35 * nodeX 23 + nodeF 35 * nodeF 23) := by
  have hp : Real.log ((121005041/250000000 : ℚ) : ℝ) ≤ ((-725628711973/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((128994959/250000000 : ℚ) : ℝ) ≤ ((-33084379589/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (121005041/250000000 : ℚ)) (a := (-725628711973/1000000000000 : ℚ))
      (b := (-33084379589/50000000000 : ℚ)) (t := (12402028759797/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_24 :
    Real.log 2 * nodeT 35 * nodeT 24 ≤
      Real.binEntropy (nodeX 35 * nodeX 24 + nodeF 35 * nodeF 24) := by
  have hp : Real.log ((48741103/100000000 : ℚ) : ℝ) ≤ ((-8983093847/12500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((51258897/100000000 : ℚ) : ℝ) ≤ ((-668280983033/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (48741103/100000000 : ℚ)) (a := (-8983093847/12500000000 : ℚ))
      (b := (-668280983033/1000000000000 : ℚ)) (t := (99446960055303/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_25 :
    Real.log 2 * nodeT 35 * nodeT 25 ≤
      Real.binEntropy (nodeX 35 * nodeX 25 + nodeF 35 * nodeF 25) := by
  have hp : Real.log ((61350237/125000000 : ℚ) : ℝ) ≤ ((-711714703069/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((63649763/125000000 : ℚ) : ℝ) ≤ ((-67491813579/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (61350237/125000000 : ℚ)) (a := (-711714703069/1000000000000 : ℚ))
      (b := (-67491813579/100000000000 : ℚ)) (t := (49814065018593/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_26 :
    Real.log 2 * nodeT 35 * nodeT 26 ≤
      Real.binEntropy (nodeX 35 * nodeX 26 + nodeF 35 * nodeF 26) := by
  have hp : Real.log ((247096381/500000000 : ℚ) : ℝ) ≤ ((-11012962991/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((252903619/500000000 : ℚ) : ℝ) ≤ ((-681599634841/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (247096381/500000000 : ℚ)) (a := (-11012962991/15625000000 : ℚ))
      (b := (-681599634841/1000000000000 : ℚ)) (t := (49885565011443/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_27 :
    Real.log 2 * nodeT 35 * nodeT 27 ≤
      Real.binEntropy (nodeX 35 * nodeX 27 + nodeF 35 * nodeF 27) := by
  have hp : Real.log ((99177639/200000000 : ℚ) : ℝ) ≤ ((-70140479097/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((100822361/200000000 : ℚ) : ℝ) ≤ ((-10702456253/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (99177639/200000000 : ℚ)) (a := (-70140479097/100000000000 : ℚ))
      (b := (-10702456253/15625000000 : ℚ)) (t := (99829990017/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_28 :
    Real.log 2 * nodeT 35 * nodeT 28 ≤
      Real.binEntropy (nodeX 35 * nodeX 28 + nodeF 35 * nodeF 28) := by
  have hp : Real.log ((124395907/250000000 : ℚ) : ℝ) ≤ ((-87248955003/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((125604093/250000000 : ℚ) : ℝ) ≤ ((-86040759597/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (124395907/250000000 : ℚ)) (a := (-87248955003/125000000000 : ℚ))
      (b := (-86040759597/125000000000 : ℚ)) (t := (49938405006159/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_29 :
    Real.log 2 * nodeT 35 * nodeT 29 ≤
      Real.binEntropy (nodeX 35 * nodeX 29 + nodeF 35 * nodeF 29) := by
  have hp : Real.log ((250487247/500000000 : ℚ) : ℝ) ≤ ((-691200089369/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((249512753/500000000 : ℚ) : ℝ) ≤ ((-139019614061/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (250487247/500000000 : ℚ)) (a := (-691200089369/1000000000000 : ℚ))
      (b := (-139019614061/200000000000 : ℚ)) (t := (9994929000507/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_30 :
    Real.log 2 * nodeT 35 * nodeT 30 ≤
      Real.binEntropy (nodeX 35 * nodeX 30 + nodeF 35 * nodeF 30) := by
  have hp : Real.log ((25066985292717/50000000000000 : ℚ) : ℝ) ≤ ((-86308919009/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24933014707283/50000000000000 : ℚ) : ℝ) ≤ ((-347915094157/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25066985292717/50000000000000 : ℚ)) (a := (-86308919009/125000000000 : ℚ))
      (b := (-347915094157/500000000000 : ℚ)) (t := (49989505001049/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_31 :
    Real.log 2 * nodeT 35 * nodeT 31 ≤
      Real.binEntropy (nodeX 35 * nodeX 31 + nodeF 35 * nodeF 31) := by
  have hp : Real.log ((25052098769857/50000000000000 : ℚ) : ℝ) ≤ ((-21595793693/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24947901230143/50000000000000 : ℚ) : ℝ) ≤ ((-347616652899/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25052098769857/50000000000000 : ℚ)) (a := (-21595793693/31250000000 : ℚ))
      (b := (-347616652899/500000000000 : ℚ)) (t := (781189921881/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_32 :
    Real.log 2 * nodeT 35 * nodeT 32 ≤
      Real.binEntropy (nodeX 35 * nodeX 32 + nodeF 35 * nodeF 32) := by
  have hp : Real.log ((6259303437891/12500000000000 : ℚ) : ℝ) ≤ ((-345829868643/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6240696562109/12500000000000 : ℚ) : ℝ) ≤ ((-69463683961/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6259303437891/12500000000000 : ℚ)) (a := (-345829868643/500000000000 : ℚ))
      (b := (-69463683961/100000000000 : ℚ)) (t := (499989950001/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_33 :
    Real.log 2 * nodeT 35 * nodeT 33 ≤
      Real.binEntropy (nodeX 35 * nodeX 33 + nodeF 35 * nodeF 33) := by
  have hp : Real.log ((25029771994701/50000000000000 : ℚ) : ℝ) ≤ ((-691957009303/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24970228005299/50000000000000 : ℚ) : ℝ) ≤ ((-138867754001/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25029771994701/50000000000000 : ℚ)) (a := (-691957009303/1000000000000 : ℚ))
      (b := (-138867754001/200000000000 : ℚ)) (t := (49999585000041/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_34 :
    Real.log 2 * nodeT 35 * nodeT 34 ≤
      Real.binEntropy (nodeX 35 * nodeX 34 + nodeF 35 * nodeF 34) := by
  have hp : Real.log ((25022328733271/50000000000000 : ℚ) : ℝ) ≤ ((-346127214923/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24977671266729/50000000000000 : ℚ) : ℝ) ≤ ((-694040728983/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25022328733271/50000000000000 : ℚ)) (a := (-346127214923/500000000000 : ℚ))
      (b := (-694040728983/1000000000000 : ℚ)) (t := (49999865000013/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_35_35 :
    Real.log 2 * nodeT 35 * nodeT 35 ≤
      Real.binEntropy (nodeX 35 * nodeX 35 + nodeF 35 * nodeF 35) := by
  have hp : Real.log ((12503721857489/25000000000000 : ℚ) : ℝ) ≤ ((-173212369069/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12496278142511/25000000000000 : ℚ) : ℝ) ≤ ((-693444973491/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12503721857489/25000000000000 : ℚ)) (a := (-173212369069/250000000000 : ℚ))
      (b := (-693444973491/1000000000000 : ℚ)) (t := (99999980000001/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_35 (j : ℕ) (hj : j ≤ 35) :
    Real.log 2 * nodeT 35 * nodeT j ≤
      Real.binEntropy (nodeX 35 * nodeX j + nodeF 35 * nodeF j) := by
  interval_cases j
  · exact pair_35_00
  · exact pair_35_01
  · exact pair_35_02
  · exact pair_35_03
  · exact pair_35_04
  · exact pair_35_05
  · exact pair_35_06
  · exact pair_35_07
  · exact pair_35_08
  · exact pair_35_09
  · exact pair_35_10
  · exact pair_35_11
  · exact pair_35_12
  · exact pair_35_13
  · exact pair_35_14
  · exact pair_35_15
  · exact pair_35_16
  · exact pair_35_17
  · exact pair_35_18
  · exact pair_35_19
  · exact pair_35_20
  · exact pair_35_21
  · exact pair_35_22
  · exact pair_35_23
  · exact pair_35_24
  · exact pair_35_25
  · exact pair_35_26
  · exact pair_35_27
  · exact pair_35_28
  · exact pair_35_29
  · exact pair_35_30
  · exact pair_35_31
  · exact pair_35_32
  · exact pair_35_33
  · exact pair_35_34
  · exact pair_35_35

end Frankl.Certificate
