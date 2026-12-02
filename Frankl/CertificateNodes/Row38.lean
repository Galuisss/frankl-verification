import Frankl.CertificateNodes.Row36

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_38_00 :
    Real.log 2 * nodeT 38 * nodeT 0 ≤
      Real.binEntropy (nodeX 38 * nodeX 0 + nodeF 38 * nodeF 0) := by
  have h : 0 ≤ nodeX 38 * nodeX 0 + nodeF 38 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 38 * nodeX 0 + nodeF 38 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_38_01 :
    Real.log 2 * nodeT 38 * nodeT 1 ≤
      Real.binEntropy (nodeX 38 * nodeX 1 + nodeF 38 * nodeF 1) := by
  have hp : Real.log ((2260349/100000000 : ℚ) : ℝ) ≤ ((-947412739961/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((97739651/100000000 : ℚ) : ℝ) ≤ ((-22862864847/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2260349/100000000 : ℚ)) (a := (-947412739961/250000000000 : ℚ))
      (b := (-22862864847/1000000000000 : ℚ)) (t := (1471420571/12500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_02 :
    Real.log 2 * nodeT 38 * nodeT 2 ≤
      Real.binEntropy (nodeX 38 * nodeX 2 + nodeF 38 * nodeF 2) := by
  have hp : Real.log ((2260349/50000000 : ℚ) : ℝ) ≤ ((-774125944821/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((47739651/50000000 : ℚ) : ℝ) ≤ ((-11565173743/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2260349/50000000 : ℚ)) (a := (-774125944821/250000000000 : ℚ))
      (b := (-11565173743/250000000000 : ℚ)) (t := (832433351/3906250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_03 :
    Real.log 2 * nodeT 38 * nodeT 3 ≤
      Real.binEntropy (nodeX 38 * nodeX 3 + nodeF 38 * nodeF 3) := by
  have hp : Real.log ((6781047/100000000 : ℚ) : ℝ) ≤ ((-336379833897/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((93218953/100000000 : ℚ) : ℝ) ≤ ((-35109563299/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6781047/100000000 : ℚ)) (a := (-336379833897/125000000000 : ℚ))
      (b := (-35109563299/500000000000 : ℚ)) (t := (14913651721/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_04 :
    Real.log 2 * nodeT 38 * nodeT 4 ≤
      Real.binEntropy (nodeX 38 * nodeX 4 + nodeF 38 * nodeF 4) := by
  have hp : Real.log ((2260349/25000000 : ℚ) : ℝ) ≤ ((-600839149681/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((22739651/25000000 : ℚ) : ℝ) ≤ ((-47382842033/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2260349/25000000 : ℚ)) (a := (-600839149681/250000000000 : ℚ))
      (b := (-47382842033/500000000000 : ℚ)) (t := (94019569571/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_05 :
    Real.log 2 * nodeT 38 * nodeT 5 ≤
      Real.binEntropy (nodeX 38 * nodeX 5 + nodeF 38 * nodeF 5) := by
  have hp : Real.log ((2260349/20000000 : ℚ) : ℝ) ≤ ((-218021304741/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((17739651/20000000 : ℚ) : ℝ) ≤ ((-59964984959/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2260349/20000000 : ℚ)) (a := (-218021304741/100000000000 : ℚ))
      (b := (-59964984959/500000000000 : ℚ)) (t := (13996870057/31250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_06 :
    Real.log 2 * nodeT 38 * nodeT 6 ≤
      Real.binEntropy (nodeX 38 * nodeX 6 + nodeF 38 * nodeF 6) := by
  have hp : Real.log ((6781047/50000000 : ℚ) : ℝ) ≤ ((-249736436327/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((43218953/50000000 : ℚ) : ℝ) ≤ ((-29148775907/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6781047/50000000 : ℚ)) (a := (-249736436327/125000000000 : ℚ))
      (b := (-29148775907/200000000000 : ℚ)) (t := (64317863617/125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_07 :
    Real.log 2 * nodeT 38 * nodeT 7 ≤
      Real.binEntropy (nodeX 38 * nodeX 7 + nodeF 38 * nodeF 7) := by
  have hp : Real.log ((15822443/100000000 : ℚ) : ℝ) ≤ ((-1843740810789/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((84177557/100000000 : ℚ) : ℝ) ≤ ((-10765115263/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (15822443/100000000 : ℚ)) (a := (-1843740810789/1000000000000 : ℚ))
      (b := (-10765115263/62500000000 : ℚ)) (t := (144129667349/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_08 :
    Real.log 2 * nodeT 38 * nodeT 8 ≤
      Real.binEntropy (nodeX 38 * nodeX 8 + nodeF 38 * nodeF 8) := by
  have hp : Real.log ((2260349/12500000 : ℚ) : ℝ) ≤ ((-427552354541/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((10239651/12500000 : ℚ) : ℝ) ≤ ((-39892221461/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2260349/12500000 : ℚ)) (a := (-427552354541/250000000000 : ℚ))
      (b := (-39892221461/200000000000 : ℚ)) (t := (157943191073/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_09 :
    Real.log 2 * nodeT 38 * nodeT 9 ≤
      Real.binEntropy (nodeX 38 * nodeX 9 + nodeF 38 * nodeF 9) := by
  have hp : Real.log ((20343141/100000000 : ℚ) : ℝ) ≤ ((-398106595627/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((79656859/100000000 : ℚ) : ℝ) ≤ ((-113721019543/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (20343141/100000000 : ℚ)) (a := (-398106595627/250000000000 : ℚ))
      (b := (-113721019543/500000000000 : ℚ)) (t := (338932271219/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_10 :
    Real.log 2 * nodeT 38 * nodeT 10 ≤
      Real.binEntropy (nodeX 38 * nodeX 10 + nodeF 38 * nodeF 10) := by
  have hp : Real.log ((2260349/10000000 : ℚ) : ℝ) ≤ ((-29741317337/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((7739651/10000000 : ℚ) : ℝ) ≤ ((-51245699369/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2260349/10000000 : ℚ)) (a := (-29741317337/20000000000 : ℚ))
      (b := (-51245699369/200000000000 : ℚ)) (t := (180032249283/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_11 :
    Real.log 2 * nodeT 38 * nodeT 11 ≤
      Real.binEntropy (nodeX 38 * nodeX 11 + nodeF 38 * nodeF 11) := by
  have hp : Real.log ((24863839/100000000 : ℚ) : ℝ) ≤ ((-695877843523/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((75136161/100000000 : ℚ) : ℝ) ≤ ((-7146705961/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24863839/100000000 : ℚ)) (a := (-695877843523/500000000000 : ℚ))
      (b := (-7146705961/25000000000 : ℚ)) (t := (379433561177/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_12 :
    Real.log 2 * nodeT 38 * nodeT 12 ≤
      Real.binEntropy (nodeX 38 * nodeX 12 + nodeF 38 * nodeF 12) := by
  have hp : Real.log ((6781047/25000000 : ℚ) : ℝ) ≤ ((-163093038757/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((18218953/25000000 : ℚ) : ℝ) ≤ ((-316413399009/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6781047/25000000 : ℚ)) (a := (-163093038757/125000000000 : ℚ))
      (b := (-316413399009/1000000000000 : ℚ)) (t := (397160706627/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_13 :
    Real.log 2 * nodeT 38 * nodeT 13 ≤
      Real.binEntropy (nodeX 38 * nodeX 13 + nodeF 38 * nodeF 13) := by
  have hp : Real.log ((29384537/100000000 : ℚ) : ℝ) ≤ ((-612350801191/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((70615463/100000000 : ℚ) : ℝ) ≤ ((-86980260701/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (29384537/100000000 : ℚ)) (a := (-612350801191/500000000000 : ℚ))
      (b := (-86980260701/250000000000 : ℚ)) (t := (206672516467/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_14 :
    Real.log 2 * nodeT 38 * nodeT 14 ≤
      Real.binEntropy (nodeX 38 * nodeX 14 + nodeF 38 * nodeF 14) := by
  have hp : Real.log ((15822443/50000000 : ℚ) : ℝ) ≤ ((-1150593630229/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((34177557/50000000 : ℚ) : ℝ) ≤ ((-190226902419/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (15822443/50000000 : ℚ)) (a := (-1150593630229/1000000000000 : ℚ))
      (b := (-190226902419/500000000000 : ℚ)) (t := (214034269229/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_15 :
    Real.log 2 * nodeT 38 * nodeT 15 ≤
      Real.binEntropy (nodeX 38 * nodeX 15 + nodeF 38 * nodeF 15) := by
  have hp : Real.log ((6781047/20000000 : ℚ) : ℝ) ≤ ((-540800379371/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((13218953/20000000 : ℚ) : ℝ) ≤ ((-6470010007/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6781047/20000000 : ℚ)) (a := (-540800379371/500000000000 : ℚ))
      (b := (-6470010007/15625000000 : ℚ)) (t := (441399621831/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_16 :
    Real.log 2 * nodeT 38 * nodeT 16 ≤
      Real.binEntropy (nodeX 38 * nodeX 16 + nodeF 38 * nodeF 16) := by
  have hp : Real.log ((2260349/6250000 : ℚ) : ℝ) ≤ ((-254265559401/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((3989651/6250000 : ℚ) : ℝ) ≤ ((-22443885267/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2260349/6250000 : ℚ)) (a := (-254265559401/250000000000 : ℚ))
      (b := (-22443885267/50000000000 : ℚ)) (t := (90679136381/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_17 :
    Real.log 2 * nodeT 38 * nodeT 17 ≤
      Real.binEntropy (nodeX 38 * nodeX 17 + nodeF 38 * nodeF 17) := by
  have hp : Real.log ((38425933/100000000 : ℚ) : ℝ) ≤ ((-239109403947/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((61574067/100000000 : ℚ) : ℝ) ≤ ((-242464697173/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (38425933/100000000 : ℚ)) (a := (-239109403947/250000000000 : ℚ))
      (b := (-242464697173/500000000000 : ℚ)) (t := (464105167711/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_18 :
    Real.log 2 * nodeT 38 * nodeT 18 ≤
      Real.binEntropy (nodeX 38 * nodeX 18 + nodeF 38 * nodeF 18) := by
  have hp : Real.log ((20343141/50000000 : ℚ) : ℝ) ≤ ((-224819800487/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((29656859/50000000 : ℚ) : ℝ) ≤ ((-20893182981/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (20343141/50000000 : ℚ)) (a := (-224819800487/250000000000 : ℚ))
      (b := (-20893182981/40000000000 : ℚ)) (t := (118392182109/125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_19 :
    Real.log 2 * nodeT 38 * nodeT 19 ≤
      Real.binEntropy (nodeX 38 * nodeX 19 + nodeF 38 * nodeF 19) := by
  have hp : Real.log ((42946631/100000000 : ℚ) : ℝ) ≤ ((-845211980677/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((57053369/100000000 : ℚ) : ℝ) ≤ ((-280591528979/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (42946631/100000000 : ℚ)) (a := (-845211980677/1000000000000 : ℚ))
      (b := (-280591528979/500000000000 : ℚ)) (t := (96364122679/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_20 :
    Real.log 2 * nodeT 38 * nodeT 20 ≤
      Real.binEntropy (nodeX 38 * nodeX 20 + nodeF 38 * nodeF 20) := by
  have hp : Real.log ((2260349/5000000 : ℚ) : ℝ) ≤ ((-79391868629/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2739651/5000000 : ℚ) : ℝ) ≤ ((-300803686203/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2260349/5000000 : ℚ)) (a := (-79391868629/100000000000 : ℚ))
      (b := (-300803686203/500000000000 : ℚ)) (t := (97777894403/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_21 :
    Real.log 2 * nodeT 38 * nodeT 21 ≤
      Real.binEntropy (nodeX 38 * nodeX 21 + nodeF 38 * nodeF 21) := by
  have hp : Real.log ((46296631/100000000 : ℚ) : ℝ) ≤ ((-770100992119/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((53703369/100000000 : ℚ) : ℝ) ≤ ((-38855903063/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (46296631/100000000 : ℚ)) (a := (-770100992119/1000000000000 : ℚ))
      (b := (-38855903063/62500000000 : ℚ)) (t := (246947910943/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_22 :
    Real.log 2 * nodeT 38 * nodeT 22 ≤
      Real.binEntropy (nodeX 38 * nodeX 22 + nodeF 38 * nodeF 22) := by
  have hp : Real.log ((116286403/250000000 : ℚ) : ℝ) ≤ ((-30616191133/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((133713597/250000000 : ℚ) : ℝ) ≤ ((-625760741091/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (116286403/250000000 : ℚ)) (a := (-30616191133/40000000000 : ℚ))
      (b := (-625760741091/1000000000000 : ℚ)) (t := (247343403033/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_23 :
    Real.log 2 * nodeT 38 * nodeT 23 ≤
      Real.binEntropy (nodeX 38 * nodeX 23 + nodeF 38 * nodeF 23) := by
  have hp : Real.log ((58688027/125000000 : ℚ) : ℝ) ≤ ((-151215600121/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((66311973/125000000 : ℚ) : ℝ) ≤ ((-39621454261/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (58688027/125000000 : ℚ)) (a := (-151215600121/200000000000 : ℚ))
      (b := (-39621454261/62500000000 : ℚ)) (t := (62008909797/62500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_24 :
    Real.log 2 * nodeT 38 * nodeT 24 ≤
      Real.binEntropy (nodeX 38 * nodeX 24 + nodeF 38 * nodeF 24) := by
  have hp : Real.log ((23693141/50000000 : ℚ) : ℝ) ≤ ((-746837408453/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((26306859/50000000 : ℚ) : ℝ) ≤ ((-160548325441/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (23693141/50000000 : ℚ)) (a := (-746837408453/1000000000000 : ℚ))
      (b := (-160548325441/250000000000 : ℚ)) (t := (497224905303/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_25 :
    Real.log 2 * nodeT 38 * nodeT 25 ≤
      Real.binEntropy (nodeX 38 * nodeX 25 + nodeF 38 * nodeF 25) := by
  have hp : Real.log ((29888839/62500000 : ℚ) : ℝ) ≤ ((-36884071181/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((32611161/62500000 : ℚ) : ℝ) ≤ ((-130102392999/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (29888839/62500000 : ℚ)) (a := (-36884071181/50000000000 : ℚ))
      (b := (-130102392999/200000000000 : ℚ)) (t := (249065368593/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_26 :
    Real.log 2 * nodeT 38 * nodeT 26 ≤
      Real.binEntropy (nodeX 38 * nodeX 26 + nodeF 38 * nodeF 26) := by
  have hp : Real.log ((120645007/250000000 : ℚ) : ℝ) ≤ ((-728608510813/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((129354993/250000000 : ℚ) : ℝ) ≤ ((-164725102319/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (120645007/250000000 : ℚ)) (a := (-728608510813/1000000000000 : ℚ))
      (b := (-164725102319/250000000000 : ℚ)) (t := (249422861443/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_27 :
    Real.log 2 * nodeT 38 * nodeT 27 ≤
      Real.binEntropy (nodeX 38 * nodeX 27 + nodeF 38 * nodeF 27) := by
  have hp : Real.log ((48475933/100000000 : ℚ) : ℝ) ≤ ((-724102738007/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((51524067/100000000 : ℚ) : ℝ) ≤ ((-663121167087/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (48475933/100000000 : ℚ)) (a := (-724102738007/1000000000000 : ℚ))
      (b := (-663121167087/1000000000000 : ℚ)) (t := (499140017/500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_28 :
    Real.log 2 * nodeT 38 * nodeT 28 ≤
      Real.binEntropy (nodeX 38 * nodeX 28 + nodeF 38 * nodeF 28) := by
  have hp : Real.log ((60867329/125000000 : ℚ) : ℝ) ≤ ((-719617176157/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((64132671/125000000 : ℚ) : ℝ) ≤ ((-667359815231/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (60867329/125000000 : ℚ)) (a := (-719617176157/1000000000000 : ℚ))
      (b := (-667359815231/1000000000000 : ℚ)) (t := (249687056159/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_29 :
    Real.log 2 * nodeT 38 * nodeT 29 ≤
      Real.binEntropy (nodeX 38 * nodeX 29 + nodeF 38 * nodeF 29) := by
  have hp : Real.log ((122824309/250000000 : ℚ) : ℝ) ≤ ((-71070596571/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((127175691/250000000 : ℚ) : ℝ) ≤ ((-675891393707/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (122824309/250000000 : ℚ)) (a := (-71070596571/100000000000 : ℚ))
      (b := (-675891393707/1000000000000 : ℚ)) (t := (49973650507/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_30 :
    Real.log 2 * nodeT 38 * nodeT 30 ≤
      Real.binEntropy (nodeX 38 * nodeX 30 + nodeF 38 * nodeF 30) := by
  have hp : Real.log ((12332539743399/25000000000000 : ℚ) : ℝ) ≤ ((-706634548089/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12667460256601/25000000000000 : ℚ) : ℝ) ≤ ((-169959825983/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12332539743399/25000000000000 : ℚ)) (a := (-706634548089/1000000000000 : ℚ))
      (b := (-169959825983/250000000000 : ℚ)) (t := (249942551049/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_31 :
    Real.log 2 * nodeT 38 * nodeT 31 ≤
      Real.binEntropy (nodeX 38 * nodeX 31 + nodeF 38 * nodeF 31) := by
  have hp : Real.log ((12369752762979/25000000000000 : ℚ) : ℝ) ≤ ((-140724325097/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12630247237021/25000000000000 : ℚ) : ℝ) ≤ ((-170695328329/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12369752762979/25000000000000 : ℚ)) (a := (-140724325097/200000000000 : ℚ))
      (b := (-170695328329/250000000000 : ℚ)) (t := (3905871881/3906250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_32 :
    Real.log 2 * nodeT 38 * nodeT 32 ≤
      Real.binEntropy (nodeX 38 * nodeX 32 + nodeF 38 * nodeF 32) := by
  have hp : Real.log ((3101741591977/6250000000000 : ℚ) : ℝ) ≤ ((-700617706143/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((3148258408023/6250000000000 : ℚ) : ℝ) ≤ ((-685732050147/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3101741591977/6250000000000 : ℚ)) (a := (-700617706143/1000000000000 : ℚ))
      (b := (-685732050147/1000000000000 : ℚ)) (t := (2499900001/2500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_33 :
    Real.log 2 * nodeT 38 * nodeT 33 ≤
      Real.binEntropy (nodeX 38 * nodeX 33 + nodeF 38 * nodeF 33) := by
  have hp : Real.log ((12425573463047/25000000000000 : ℚ) : ℝ) ≤ ((-34955954999/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12574426536953/25000000000000 : ℚ) : ℝ) ≤ ((-343605356671/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12425573463047/25000000000000 : ℚ)) (a := (-34955954999/50000000000 : ℚ))
      (b := (-343605356671/500000000000 : ℚ)) (t := (249992950041/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_34 :
    Real.log 2 * nodeT 38 * nodeT 34 ≤
      Real.binEntropy (nodeX 38 * nodeX 34 + nodeF 38 * nodeF 34) := by
  have hp : Real.log ((12444179972837/25000000000000 : ℚ) : ℝ) ≤ ((-348811391657/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12555820027163/25000000000000 : ℚ) : ℝ) ≤ ((-1721728799/2500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12444179972837/25000000000000 : ℚ)) (a := (-348811391657/500000000000 : ℚ))
      (b := (-1721728799/2500000000 : ℚ)) (t := (249994350013/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_35 :
    Real.log 2 * nodeT 38 * nodeT 35 ≤
      Real.binEntropy (nodeX 38 * nodeX 35 + nodeF 38 * nodeF 35) := by
  have hp : Real.log ((6240696788883/12500000000000 : ℚ) : ℝ) ≤ ((-86829600409/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6259303211117/12500000000000 : ℚ) : ℝ) ≤ ((-172914943379/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6240696788883/12500000000000 : ℚ)) (a := (-86829600409/125000000000 : ℚ))
      (b := (-172914943379/250000000000 : ℚ)) (t := (499989950001/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_36 :
    Real.log 2 * nodeT 38 * nodeT 36 ≤
      Real.binEntropy (nodeX 38 * nodeX 36 + nodeF 38 * nodeF 36) := by
  have hp : Real.log ((6259303298673/12500000000000 : ℚ) : ℝ) ≤ ((-86457469941/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6240696701327/12500000000000 : ℚ) : ℝ) ≤ ((-347318408651/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6259303298673/12500000000000 : ℚ)) (a := (-86457469941/125000000000 : ℚ))
      (b := (-347318408651/500000000000 : ℚ)) (t := (499989950001/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_37 :
    Real.log 2 * nodeT 38 * nodeT 37 ≤
      Real.binEntropy (nodeX 38 * nodeX 37 + nodeF 38 * nodeF 37) := by
  have hp : Real.log ((502232808091/1000000000000 : ℚ) : ℝ) ≤ ((-688691505653/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((497767191909/1000000000000 : ℚ) : ℝ) ≤ ((-348811398693/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (502232808091/1000000000000 : ℚ)) (a := (-688691505653/1000000000000 : ℚ))
      (b := (-348811398693/500000000000 : ℚ)) (t := (249994350013/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_38_38 :
    Real.log 2 * nodeT 38 * nodeT 38 ≤
      Real.binEntropy (nodeX 38 * nodeX 38 + nodeF 38 * nodeF 38) := by
  have hp : Real.log ((3148258451801/6250000000000 : ℚ) : ℝ) ≤ ((-342866018121/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((3101741548199/6250000000000 : ℚ) : ℝ) ≤ ((-700617720257/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3148258451801/6250000000000 : ℚ)) (a := (-342866018121/500000000000 : ℚ))
      (b := (-700617720257/1000000000000 : ℚ)) (t := (2499900001/2500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_38 (j : ℕ) (hj : j ≤ 38) :
    Real.log 2 * nodeT 38 * nodeT j ≤
      Real.binEntropy (nodeX 38 * nodeX j + nodeF 38 * nodeF j) := by
  interval_cases j
  · exact pair_38_00
  · exact pair_38_01
  · exact pair_38_02
  · exact pair_38_03
  · exact pair_38_04
  · exact pair_38_05
  · exact pair_38_06
  · exact pair_38_07
  · exact pair_38_08
  · exact pair_38_09
  · exact pair_38_10
  · exact pair_38_11
  · exact pair_38_12
  · exact pair_38_13
  · exact pair_38_14
  · exact pair_38_15
  · exact pair_38_16
  · exact pair_38_17
  · exact pair_38_18
  · exact pair_38_19
  · exact pair_38_20
  · exact pair_38_21
  · exact pair_38_22
  · exact pair_38_23
  · exact pair_38_24
  · exact pair_38_25
  · exact pair_38_26
  · exact pair_38_27
  · exact pair_38_28
  · exact pair_38_29
  · exact pair_38_30
  · exact pair_38_31
  · exact pair_38_32
  · exact pair_38_33
  · exact pair_38_34
  · exact pair_38_35
  · exact pair_38_36
  · exact pair_38_37
  · exact pair_38_38

end Frankl.Certificate
