import Frankl.CertificateNodes.Row39

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_41_00 :
    Real.log 2 * nodeT 41 * nodeT 0 ≤
      Real.binEntropy (nodeX 41 * nodeX 0 + nodeF 41 * nodeF 0) := by
  have h : 0 ≤ nodeX 41 * nodeX 0 + nodeF 41 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 41 * nodeX 0 + nodeF 41 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_41_01 :
    Real.log 2 * nodeT 41 * nodeT 1 ≤
      Real.binEntropy (nodeX 41 * nodeX 1 + nodeF 41 * nodeF 1) := by
  have hp : Real.log ((8796237/400000000 : ℚ) : ℝ) ≤ ((-3817140530709/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((391203763/400000000 : ℚ) : ℝ) ≤ ((-22235989869/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8796237/400000000 : ℚ)) (a := (-3817140530709/1000000000000 : ℚ))
      (b := (-22235989869/1000000000000 : ℚ)) (t := (147114128979/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_02 :
    Real.log 2 * nodeT 41 * nodeT 2 ≤
      Real.binEntropy (nodeX 41 * nodeX 2 + nodeF 41 * nodeF 2) := by
  have hp : Real.log ((8796237/200000000 : ℚ) : ℝ) ≤ ((-62479867003/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((191203763/200000000 : ℚ) : ℝ) ≤ ((-44977685159/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8796237/200000000 : ℚ)) (a := (-62479867003/20000000000 : ℚ))
      (b := (-44977685159/1000000000000 : ℚ)) (t := (83227535199/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_03 :
    Real.log 2 * nodeT 41 * nodeT 3 ≤
      Real.binEntropy (nodeX 41 * nodeX 3 + nodeF 41 * nodeF 3) := by
  have hp : Real.log ((26388711/400000000 : ℚ) : ℝ) ≤ ((-2718528242041/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((373611289/400000000 : ℚ) : ℝ) ≤ ((-68248624397/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26388711/400000000 : ℚ)) (a := (-2718528242041/1000000000000 : ℚ))
      (b := (-68248624397/1000000000000 : ℚ)) (t := (1491082105329/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_04 :
    Real.log 2 * nodeT 41 * nodeT 4 ≤
      Real.binEntropy (nodeX 41 * nodeX 4 + nodeF 41 * nodeF 4) := by
  have hp : Real.log ((8796237/100000000 : ℚ) : ℝ) ≤ ((-243084616959/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((91203763/100000000 : ℚ) : ℝ) ≤ ((-92074028791/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8796237/100000000 : ℚ)) (a := (-243084616959/100000000000 : ℚ))
      (b := (-92074028791/1000000000000 : ℚ)) (t := (9400172429979/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_05 :
    Real.log 2 * nodeT 41 * nodeT 5 ≤
      Real.binEntropy (nodeX 41 * nodeX 5 + nodeF 41 * nodeF 5) := by
  have hp : Real.log ((8796237/80000000 : ℚ) : ℝ) ≤ ((-88308104731/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((71203763/80000000 : ℚ) : ℝ) ≤ ((-4659238661/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8796237/80000000 : ℚ)) (a := (-88308104731/40000000000 : ℚ))
      (b := (-4659238661/40000000000 : ℚ)) (t := (1399421339793/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_06 :
    Real.log 2 * nodeT 41 * nodeT 6 ≤
      Real.binEntropy (nodeX 41 * nodeX 6 + nodeF 41 * nodeF 6) := by
  have hp : Real.log ((26388711/200000000 : ℚ) : ℝ) ≤ ((-2025381061481/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((173611289/200000000 : ℚ) : ℝ) ≤ ((-141498537631/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26388711/200000000 : ℚ)) (a := (-2025381061481/1000000000000 : ℚ))
      (b := (-141498537631/1000000000000 : ℚ)) (t := (6430565584233/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_07 :
    Real.log 2 * nodeT 41 * nodeT 7 ≤
      Real.binEntropy (nodeX 41 * nodeX 7 + nodeF 41 * nodeF 7) := by
  have hp : Real.log ((61573659/400000000 : ℚ) : ℝ) ≤ ((-935615190827/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((338426341/400000000 : ℚ) : ℝ) ≤ ((-167158082567/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (61573659/400000000 : ℚ)) (a := (-935615190827/500000000000 : ℚ))
      (b := (-167158082567/1000000000000 : ℚ)) (t := (14410231099101/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_08 :
    Real.log 2 * nodeT 41 * nodeT 8 ≤
      Real.binEntropy (nodeX 41 * nodeX 8 + nodeF 41 * nodeF 8) := by
  have hp : Real.log ((8796237/50000000 : ℚ) : ℝ) ≤ ((-173769898903/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((41203763/50000000 : ℚ) : ℝ) ≤ ((-12093338643/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8796237/50000000 : ℚ)) (a := (-173769898903/100000000000 : ℚ))
      (b := (-12093338643/62500000000 : ℚ)) (t := (15791321285577/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_09 :
    Real.log 2 * nodeT 41 * nodeT 9 ≤
      Real.binEntropy (nodeX 41 * nodeX 9 + nodeF 41 * nodeF 9) := by
  have hp : Real.log ((79166133/400000000 : ℚ) : ℝ) ≤ ((-1619915953373/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((320833867/400000000 : ℚ) : ℝ) ≤ ((-44108221247/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (79166133/400000000 : ℚ)) (a := (-1619915953373/1000000000000 : ℚ))
      (b := (-44108221247/200000000000 : ℚ)) (t := (33886794058731/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_10 :
    Real.log 2 * nodeT 41 * nodeT 10 ≤
      Real.binEntropy (nodeX 41 * nodeX 10 + nodeF 41 * nodeF 10) := by
  have hp : Real.log ((8796237/40000000 : ℚ) : ℝ) ≤ ((-302911087543/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((31203763/40000000 : ℚ) : ℝ) ≤ ((-248340757593/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8796237/40000000 : ℚ)) (a := (-302911087543/200000000000 : ℚ))
      (b := (-248340757593/1000000000000 : ℚ)) (t := (17999807847867/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_11 :
    Real.log 2 * nodeT 41 * nodeT 11 ≤
      Real.binEntropy (nodeX 41 * nodeX 11 + nodeF 41 * nodeF 11) := by
  have hp : Real.log ((96758607/400000000 : ℚ) : ℝ) ≤ ((-1419245257911/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((303241393/400000000 : ℚ) : ℝ) ≤ ((-138467691103/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (96758607/400000000 : ℚ)) (a := (-1419245257911/1000000000000 : ℚ))
      (b := (-138467691103/500000000000 : ℚ)) (t := (37936154324673/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_12 :
    Real.log 2 * nodeT 41 * nodeT 12 ≤
      Real.binEntropy (nodeX 41 * nodeX 12 + nodeF 41 * nodeF 12) := by
  have hp : Real.log ((26388711/100000000 : ℚ) : ℝ) ≤ ((-1332233880921/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((73611289/100000000 : ℚ) : ℝ) ≤ ((-15318589443/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26388711/100000000 : ℚ)) (a := (-1332233880921/1000000000000 : ℚ))
      (b := (-15318589443/50000000000 : ℚ)) (t := (39708532401723/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_13 :
    Real.log 2 * nodeT 41 * nodeT 13 ≤
      Real.binEntropy (nodeX 41 * nodeX 13 + nodeF 41 * nodeF 13) := by
  have hp : Real.log ((114351081/400000000 : ℚ) : ℝ) ≤ ((-9782743541/7812500000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((285648919/400000000 : ℚ) : ℝ) ≤ ((-336701046293/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (114351081/400000000 : ℚ)) (a := (-9782743541/7812500000 : ℚ))
      (b := (-336701046293/1000000000000 : ℚ)) (t := (20663328923883/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_14 :
    Real.log 2 * nodeT 41 * nodeT 14 ≤
      Real.binEntropy (nodeX 41 * nodeX 14 + nodeF 41 * nodeF 14) := by
  have hp : Real.log ((61573659/200000000 : ℚ) : ℝ) ≤ ((-589041600547/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((138426341/200000000 : ℚ) : ℝ) ≤ ((-183989508163/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (61573659/200000000 : ℚ)) (a := (-589041600547/500000000000 : ℚ))
      (b := (-183989508163/500000000000 : ℚ)) (t := (21399364471221/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_15 :
    Real.log 2 * nodeT 41 * nodeT 15 ≤
      Real.binEntropy (nodeX 41 * nodeX 15 + nodeF 41 * nodeF 15) := by
  have hp : Real.log ((26388711/80000000 : ℚ) : ℝ) ≤ ((-1109090329607/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((53611289/80000000 : ℚ) : ℝ) ≤ ((-200133486549/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26388711/80000000 : ℚ)) (a := (-1109090329607/1000000000000 : ℚ))
      (b := (-200133486549/500000000000 : ℚ)) (t := (44131584250719/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_16 :
    Real.log 2 * nodeT 41 * nodeT 16 ≤
      Real.binEntropy (nodeX 41 * nodeX 16 + nodeF 41 * nodeF 16) := by
  have hp : Real.log ((8796237/25000000 : ℚ) : ℝ) ≤ ((-104455180847/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((16203763/25000000 : ℚ) : ℝ) ≤ ((-433632325649/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8796237/25000000 : ℚ)) (a := (-104455180847/100000000000 : ℚ))
      (b := (-433632325649/1000000000000 : ℚ)) (t := (9066192513669/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_17 :
    Real.log 2 * nodeT 41 * nodeT 17 ≤
      Real.binEntropy (nodeX 41 * nodeX 17 + nodeF 41 * nodeF 17) := by
  have hp : Real.log ((149536029/400000000 : ℚ) : ℝ) ≤ ((-983927186653/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((250463971/400000000 : ℚ) : ℝ) ≤ ((-468149465267/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (149536029/400000000 : ℚ)) (a := (-983927186653/1000000000000 : ℚ))
      (b := (-468149465267/1000000000000 : ℚ)) (t := (46401707878839/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_18 :
    Real.log 2 * nodeT 41 * nodeT 18 ≤
      Real.binEntropy (nodeX 41 * nodeX 18 + nodeF 41 * nodeF 18) := by
  have hp : Real.log ((79166133/200000000 : ℚ) : ℝ) ≤ ((-926768772813/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((120833867/200000000 : ℚ) : ℝ) ≤ ((-62987595547/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (79166133/200000000 : ℚ)) (a := (-926768772813/1000000000000 : ℚ))
      (b := (-62987595547/125000000000 : ℚ)) (t := (11836971082341/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_19 :
    Real.log 2 * nodeT 41 * nodeT 19 ≤
      Real.binEntropy (nodeX 41 * nodeX 19 + nodeF 41 * nodeF 19) := by
  have hp : Real.log ((167128503/400000000 : ℚ) : ℝ) ≤ ((-872701551543/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((232871497/400000000 : ℚ) : ℝ) ≤ ((-540977760701/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (167128503/400000000 : ℚ)) (a := (-872701551543/1000000000000 : ℚ))
      (b := (-540977760701/1000000000000 : ℚ)) (t := (9634583240271/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_20 :
    Real.log 2 * nodeT 41 * nodeT 20 ≤
      Real.binEntropy (nodeX 41 * nodeX 20 + nodeF 41 * nodeF 20) := by
  have hp : Real.log ((8796237/20000000 : ℚ) : ℝ) ≤ ((-164281651431/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11203763/20000000 : ℚ) : ℝ) ≤ ((-9054415149/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8796237/20000000 : ℚ)) (a := (-164281651431/200000000000 : ℚ))
      (b := (-9054415149/15625000000 : ℚ)) (t := (9775933578747/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_21 :
    Real.log 2 * nodeT 41 * nodeT 21 ≤
      Real.binEntropy (nodeX 41 * nodeX 21 + nodeF 41 * nodeF 21) := by
  have hp : Real.log ((180928503/400000000 : ℚ) : ℝ) ≤ ((-396681302463/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((219071497/400000000 : ℚ) : ℝ) ≤ ((-75258300031/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (180928503/400000000 : ℚ)) (a := (-396681302463/500000000000 : ℚ))
      (b := (-75258300031/125000000000 : ℚ)) (t := (24690103929207/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_22 :
    Real.log 2 * nodeT 41 * nodeT 22 ≤
      Real.binEntropy (nodeX 41 * nodeX 22 + nodeF 41 * nodeF 22) := by
  have hp : Real.log ((454823139/1000000000 : ℚ) : ℝ) ≤ ((-12310103767/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((545176861/1000000000 : ℚ) : ℝ) ≤ ((-606645021363/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (454823139/1000000000 : ℚ)) (a := (-12310103767/15625000000 : ℚ))
      (b := (-606645021363/1000000000000 : ℚ)) (t := (24729645631617/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_23 :
    Real.log 2 * nodeT 41 * nodeT 23 ≤
      Real.binEntropy (nodeX 41 * nodeX 23 + nodeF 41 * nodeF 23) := by
  have hp : Real.log ((229913451/500000000 : ℚ) : ℝ) ≤ ((-388452580157/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((270086549/500000000 : ℚ) : ℝ) ≤ ((-307932819467/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (229913451/500000000 : ℚ)) (a := (-388452580157/500000000000 : ℚ))
      (b := (-307932819467/500000000000 : ℚ)) (t := (6199714027053/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_24 :
    Real.log 2 * nodeT 41 * nodeT 24 ≤
      Real.binEntropy (nodeX 41 * nodeX 24 + nodeF 41 * nodeF 24) := by
  have hp : Real.log ((92966133/200000000 : ℚ) : ℝ) ≤ ((-191520525251/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((107033867/200000000 : ℚ) : ℝ) ≤ ((-39073254259/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (92966133/200000000 : ℚ)) (a := (-191520525251/250000000000 : ℚ))
      (b := (-39073254259/62500000000 : ℚ)) (t := (49713053012847/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_25 :
    Real.log 2 * nodeT 41 * nodeT 25 ≤
      Real.binEntropy (nodeX 41 * nodeX 25 + nodeF 41 * nodeF 25) := by
  have hp : Real.log ((117458607/250000000 : ℚ) : ℝ) ≤ ((-755374927191/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((132541393/250000000 : ℚ) : ℝ) ≤ ((-634565921219/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (117458607/250000000 : ℚ)) (a := (-755374927191/1000000000000 : ℚ))
      (b := (-634565921219/1000000000000 : ℚ)) (t := (24901809504057/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_26 :
    Real.log 2 * nodeT 41 * nodeT 26 ≤
      Real.binEntropy (nodeX 41 * nodeX 26 + nodeF 41 * nodeF 26) := by
  have hp : Real.log ((474838191/1000000000 : ℚ) : ℝ) ≤ ((-148956236701/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((525161809/1000000000 : ℚ) : ℝ) ≤ ((-322024428127/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (474838191/1000000000 : ℚ)) (a := (-148956236701/200000000000 : ℚ))
      (b := (-322024428127/500000000000 : ℚ)) (t := (24937552003707/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_27 :
    Real.log 2 * nodeT 41 * nodeT 27 ≤
      Real.binEntropy (nodeX 41 * nodeX 27 + nodeF 41 * nodeF 27) := by
  have hp : Real.log ((190936029/400000000 : ℚ) : ℝ) ≤ ((-36976305093/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((209063971/400000000 : ℚ) : ℝ) ≤ ((-648824260633/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (190936029/400000000 : ℚ)) (a := (-36976305093/50000000000 : ℚ))
      (b := (-648824260633/1000000000000 : ℚ)) (t := (49904527833/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_28 :
    Real.log 2 * nodeT 41 * nodeT 28 ≤
      Real.binEntropy (nodeX 41 * nodeX 28 + nodeF 41 * nodeF 28) := by
  have hp : Real.log ((239920977/500000000 : ℚ) : ℝ) ≤ ((-146859698359/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((260079023/500000000 : ℚ) : ℝ) ≤ ((-653622578967/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (239920977/500000000 : ℚ)) (a := (-146859698359/200000000000 : ℚ))
      (b := (-653622578967/1000000000000 : ℚ)) (t := (24963966460791/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_29 :
    Real.log 2 * nodeT 41 * nodeT 29 ≤
      Real.binEntropy (nodeX 41 * nodeX 29 + nodeF 41 * nodeF 29) := by
  have hp : Real.log ((484845717/1000000000 : ℚ) : ℝ) ≤ ((-723924547927/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((515154283/1000000000 : ℚ) : ℝ) ≤ ((-663288844539/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (484845717/1000000000 : ℚ)) (a := (-723924547927/1000000000000 : ℚ))
      (b := (-663288844539/1000000000000 : ℚ)) (t := (4996416531843/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_30 :
    Real.log 2 * nodeT 41 * nodeT 30 ≤
      Real.binEntropy (nodeX 41 * nodeX 30 + nodeF 41 * nodeF 30) := by
  have hp : Real.log ((48794283265887/100000000000000 : ℚ) : ℝ) ≤ ((-358778513089/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((51205716734113/100000000000000 : ℚ) : ℝ) ≤ ((-669319005209/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (48794283265887/100000000000000 : ℚ)) (a := (-358778513089/500000000000 : ℚ))
      (b := (-669319005209/1000000000000 : ℚ)) (t := (24989511100401/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_31 :
    Real.log 2 * nodeT 41 * nodeT 31 ≤
      Real.binEntropy (nodeX 41 * nodeX 31 + nodeF 41 * nodeF 31) := by
  have hp : Real.log ((49062218834427/100000000000000 : ℚ) : ℝ) ≤ ((-356040460611/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((50937781165573/100000000000000 : ℚ) : ℝ) ≤ ((-42160329699/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49062218834427/100000000000000 : ℚ)) (a := (-356040460611/500000000000 : ℚ))
      (b := (-42160329699/62500000000 : ℚ)) (t := (390513053169/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_32 :
    Real.log 2 * nodeT 41 * nodeT 32 ≤
      Real.binEntropy (nodeX 41 * nodeX 32 + nodeF 41 * nodeF 32) := by
  have hp : Real.log ((12332539074801/25000000000000 : ℚ) : ℝ) ≤ ((-706634602303/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12667460925199/25000000000000 : ℚ) : ℝ) ≤ ((-679839251151/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12332539074801/25000000000000 : ℚ)) (a := (-706634602303/1000000000000 : ℚ))
      (b := (-679839251151/1000000000000 : ℚ)) (t := (249942551049/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_33 :
    Real.log 2 * nodeT 41 * nodeT 33 ≤
      Real.binEntropy (nodeX 41 * nodeX 33 + nodeF 41 * nodeF 33) := by
  have hp : Real.log ((49464125979711/100000000000000 : ℚ) : ℝ) ≤ ((-140784501367/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((50535874020289/100000000000000 : ℚ) : ℝ) ≤ ((-341243362631/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49464125979711/100000000000000 : ℚ)) (a := (-140784501367/200000000000 : ℚ))
      (b := (-341243362631/500000000000 : ℚ)) (t := (24994550043009/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_34 :
    Real.log 2 * nodeT 41 * nodeT 34 ≤
      Real.binEntropy (nodeX 41 * nodeX 34 + nodeF 41 * nodeF 34) := by
  have hp : Real.log ((49598093763981/100000000000000 : ℚ) : ℝ) ≤ ((-70121778517/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((50401906236019/100000000000000 : ℚ) : ℝ) ≤ ((-685141189479/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49598093763981/100000000000000 : ℚ)) (a := (-70121778517/100000000000 : ℚ))
      (b := (-685141189479/1000000000000 : ℚ)) (t := (24994690013637/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_35 :
    Real.log 2 * nodeT 41 * nodeT 35 ≤
      Real.binEntropy (nodeX 41 * nodeX 35 + nodeF 41 * nodeF 35) := by
  have hp : Real.log ((24933015614379/50000000000000 : ℚ) : ℝ) ≤ ((-173957537983/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25066984385621/50000000000000 : ℚ) : ℝ) ≤ ((-690471388259/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24933015614379/50000000000000 : ℚ)) (a := (-173957537983/250000000000 : ℚ))
      (b := (-690471388259/1000000000000 : ℚ)) (t := (49989505001049/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_36 :
    Real.log 2 * nodeT 41 * nodeT 36 ≤
      Real.binEntropy (nodeX 41 * nodeX 36 + nodeF 41 * nodeF 36) := by
  have hp : Real.log ((25066983398649/50000000000000 : ℚ) : ℝ) ≤ ((-43154464227/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24933016601351/50000000000000 : ℚ) : ℝ) ≤ ((-695830112347/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25066983398649/50000000000000 : ℚ)) (a := (-43154464227/62500000000 : ℚ))
      (b := (-695830112347/1000000000000 : ℚ)) (t := (49989505001049/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_37 :
    Real.log 2 * nodeT 41 * nodeT 37 ≤
      Real.binEntropy (nodeX 41 * nodeX 37 + nodeF 41 * nodeF 37) := by
  have hp : Real.log ((2016076170483/4000000000000 : ℚ) : ℝ) ≤ ((-685141228643/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1983923829517/4000000000000 : ℚ) : ℝ) ≤ ((-701217745371/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2016076170483/4000000000000 : ℚ)) (a := (-685141228643/1000000000000 : ℚ))
      (b := (-701217745371/1000000000000 : ℚ)) (t := (24994690013637/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_38 :
    Real.log 2 * nodeT 41 * nodeT 38 ≤
      Real.binEntropy (nodeX 41 * nodeX 38 + nodeF 41 * nodeF 38) := by
  have hp : Real.log ((12667460431713/25000000000000 : ℚ) : ℝ) ≤ ((-169959822527/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12332539568287/25000000000000 : ℚ) : ℝ) ≤ ((-44164660143/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12667460431713/25000000000000 : ℚ)) (a := (-169959822527/250000000000 : ℚ))
      (b := (-44164660143/62500000000 : ℚ)) (t := (249942551049/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_39 :
    Real.log 2 * nodeT 41 * nodeT 39 ≤
      Real.binEntropy (nodeX 41 * nodeX 39 + nodeF 41 * nodeF 39) := by
  have hp : Real.log ((25401904755561/50000000000000 : ℚ) : ℝ) ≤ ((-135439768767/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24598095244439/50000000000000 : ℚ) : ℝ) ≤ ((-177338498643/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25401904755561/50000000000000 : ℚ)) (a := (-135439768767/200000000000 : ℚ))
      (b := (-177338498643/250000000000 : ℚ)) (t := (9997487087067/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_40 :
    Real.log 2 * nodeT 41 * nodeT 40 ≤
      Real.binEntropy (nodeX 41 * nodeX 40 + nodeF 41 * nodeF 40) := by
  have hp : Real.log ((50937779191629/100000000000000 : ℚ) : ℝ) ≤ ((-42160332121/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49062220808371/100000000000000 : ℚ) : ℝ) ≤ ((-178020220247/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50937779191629/100000000000000 : ℚ)) (a := (-42160332121/62500000000 : ℚ))
      (b := (-178020220247/250000000000 : ℚ)) (t := (390513053169/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_41_41 :
    Real.log 2 * nodeT 41 * nodeT 41 ≤
      Real.binEntropy (nodeX 41 * nodeX 41 + nodeF 41 * nodeF 41) := by
  have hp : Real.log ((51205714760169/100000000000000 : ℚ) : ℝ) ≤ ((-334659521879/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((48794285239831/100000000000000 : ℚ) : ℝ) ≤ ((-179389246431/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51205714760169/100000000000000 : ℚ)) (a := (-334659521879/500000000000 : ℚ))
      (b := (-179389246431/250000000000 : ℚ)) (t := (24989511100401/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_41 (j : ℕ) (hj : j ≤ 41) :
    Real.log 2 * nodeT 41 * nodeT j ≤
      Real.binEntropy (nodeX 41 * nodeX j + nodeF 41 * nodeF j) := by
  interval_cases j
  · exact pair_41_00
  · exact pair_41_01
  · exact pair_41_02
  · exact pair_41_03
  · exact pair_41_04
  · exact pair_41_05
  · exact pair_41_06
  · exact pair_41_07
  · exact pair_41_08
  · exact pair_41_09
  · exact pair_41_10
  · exact pair_41_11
  · exact pair_41_12
  · exact pair_41_13
  · exact pair_41_14
  · exact pair_41_15
  · exact pair_41_16
  · exact pair_41_17
  · exact pair_41_18
  · exact pair_41_19
  · exact pair_41_20
  · exact pair_41_21
  · exact pair_41_22
  · exact pair_41_23
  · exact pair_41_24
  · exact pair_41_25
  · exact pair_41_26
  · exact pair_41_27
  · exact pair_41_28
  · exact pair_41_29
  · exact pair_41_30
  · exact pair_41_31
  · exact pair_41_32
  · exact pair_41_33
  · exact pair_41_34
  · exact pair_41_35
  · exact pair_41_36
  · exact pair_41_37
  · exact pair_41_38
  · exact pair_41_39
  · exact pair_41_40
  · exact pair_41_41

end Frankl.Certificate
