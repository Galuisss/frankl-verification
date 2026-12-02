import Frankl.CertificateNodes.Row32

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_34_00 :
    Real.log 2 * nodeT 34 * nodeT 0 ≤
      Real.binEntropy (nodeX 34 * nodeX 0 + nodeF 34 * nodeF 0) := by
  have h : 0 ≤ nodeX 34 * nodeX 0 + nodeF 34 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 34 * nodeX 0 + nodeF 34 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_34_01 :
    Real.log 2 * nodeT 34 * nodeT 1 ≤
      Real.binEntropy (nodeX 34 * nodeX 1 + nodeF 34 * nodeF 1) := by
  have hp : Real.log ((9531713/400000000 : ℚ) : ℝ) ≤ ((-3736840097427/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((390468287/400000000 : ℚ) : ℝ) ≤ ((-2411779239/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9531713/400000000 : ℚ)) (a := (-3736840097427/1000000000000 : ℚ))
      (b := (-2411779239/100000000000 : ℚ)) (t := (147144617423/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_02 :
    Real.log 2 * nodeT 34 * nodeT 2 ≤
      Real.binEntropy (nodeX 34 * nodeX 2 + nodeF 34 * nodeF 2) := by
  have hp : Real.log ((9531713/200000000 : ℚ) : ℝ) ≤ ((-3043692916867/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((190468287/200000000 : ℚ) : ℝ) ≤ ((-48831658277/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9531713/200000000 : ℚ)) (a := (-3043692916867/1000000000000 : ℚ))
      (b := (-48831658277/1000000000000 : ℚ)) (t := (83244783563/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_03 :
    Real.log 2 * nodeT 34 * nodeT 3 ≤
      Real.binEntropy (nodeX 34 * nodeX 3 + nodeF 34 * nodeF 3) := by
  have hp : Real.log ((28595139/400000000 : ℚ) : ℝ) ≤ ((-2638227808759/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((371404861/400000000 : ℚ) : ℝ) ≤ ((-74171809957/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (28595139/400000000 : ℚ)) (a := (-2638227808759/1000000000000 : ℚ))
      (b := (-74171809957/1000000000000 : ℚ)) (t := (1491391122373/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_04 :
    Real.log 2 * nodeT 34 * nodeT 4 ≤
      Real.binEntropy (nodeX 34 * nodeX 4 + nodeF 34 * nodeF 4) := by
  have hp : Real.log ((9531713/100000000 : ℚ) : ℝ) ≤ ((-587636434077/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((90468287/100000000 : ℚ) : ℝ) ≤ ((-5008540829/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9531713/100000000 : ℚ)) (a := (-587636434077/250000000000 : ℚ))
      (b := (-5008540829/50000000000 : ℚ)) (t := (9402120554423/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_05 :
    Real.log 2 * nodeT 34 * nodeT 5 ≤
      Real.binEntropy (nodeX 34 * nodeX 5 + nodeF 34 * nodeF 5) := by
  have hp : Real.log ((9531713/80000000 : ℚ) : ℝ) ≤ ((-2127402184993/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((70468287/80000000 : ℚ) : ℝ) ≤ ((-126863855843/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9531713/80000000 : ℚ)) (a := (-2127402184993/1000000000000 : ℚ))
      (b := (-126863855843/1000000000000 : ℚ)) (t := (1399711360741/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_06 :
    Real.log 2 * nodeT 34 * nodeT 6 ≤
      Real.binEntropy (nodeX 34 * nodeX 6 + nodeF 34 * nodeF 6) := by
  have hp : Real.log ((28595139/200000000 : ℚ) : ℝ) ≤ ((-1945080628199/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((171404861/200000000 : ℚ) : ℝ) ≤ ((-154289000223/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (28595139/200000000 : ℚ)) (a := (-1945080628199/1000000000000 : ℚ))
      (b := (-154289000223/1000000000000 : ℚ)) (t := (6431898277021/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_07 :
    Real.log 2 * nodeT 34 * nodeT 7 ≤
      Real.binEntropy (nodeX 34 * nodeX 7 + nodeF 34 * nodeF 7) := by
  have hp : Real.log ((66721991/400000000 : ℚ) : ℝ) ≤ ((-447732487093/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((333278009/400000000 : ℚ) : ℝ) ≤ ((-36497508713/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (66721991/400000000 : ℚ)) (a := (-447732487093/250000000000 : ℚ))
      (b := (-36497508713/200000000000 : ℚ)) (t := (14413217525537/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_08 :
    Real.log 2 * nodeT 34 * nodeT 8 ≤
      Real.binEntropy (nodeX 34 * nodeX 8 + nodeF 34 * nodeF 8) := by
  have hp : Real.log ((9531713/50000000 : ℚ) : ℝ) ≤ ((-414349638937/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((40468287/50000000 : ℚ) : ℝ) ≤ ((-211504375083/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9531713/50000000 : ℚ)) (a := (-414349638937/250000000000 : ℚ))
      (b := (-211504375083/1000000000000 : ℚ)) (t := (15794593933949/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_09 :
    Real.log 2 * nodeT 34 * nodeT 9 ≤
      Real.binEntropy (nodeX 34 * nodeX 9 + nodeF 34 * nodeF 9) := by
  have hp : Real.log ((85785417/400000000 : ℚ) : ℝ) ≤ ((-1539615520091/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((314214583/400000000 : ℚ) : ℝ) ≤ ((-241388409247/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (85785417/400000000 : ℚ)) (a := (-1539615520091/1000000000000 : ℚ))
      (b := (-241388409247/1000000000000 : ℚ)) (t := (33893816875847/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_10 :
    Real.log 2 * nodeT 34 * nodeT 10 ≤
      Real.binEntropy (nodeX 34 * nodeX 10 + nodeF 34 * nodeF 10) := by
  have hp : Real.log ((9531713/40000000 : ℚ) : ℝ) ≤ ((-1434255004433/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((30468287/40000000 : ℚ) : ℝ) ≤ ((-10887723277/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9531713/40000000 : ℚ)) (a := (-1434255004433/1000000000000 : ℚ))
      (b := (-10887723277/40000000000 : ℚ)) (t := (18003538190679/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_11 :
    Real.log 2 * nodeT 34 * nodeT 11 ≤
      Real.binEntropy (nodeX 34 * nodeX 11 + nodeF 34 * nodeF 11) := by
  have hp : Real.log ((104848843/400000000 : ℚ) : ℝ) ≤ ((-1338944824629/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((295151157/400000000 : ℚ) : ℝ) ≤ ((-60795385077/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (104848843/400000000 : ℚ)) (a := (-1338944824629/1000000000000 : ℚ))
      (b := (-60795385077/200000000000 : ℚ)) (t := (37944016345301/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_12 :
    Real.log 2 * nodeT 34 * nodeT 12 ≤
      Real.binEntropy (nodeX 34 * nodeX 12 + nodeF 34 * nodeF 12) := by
  have hp : Real.log ((28595139/100000000 : ℚ) : ℝ) ≤ ((-1251933447639/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((71404861/100000000 : ℚ) : ℝ) ≤ ((-84201059431/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (28595139/100000000 : ℚ)) (a := (-1251933447639/1000000000000 : ℚ))
      (b := (-84201059431/250000000000 : ℚ)) (t := (39716761736151/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_13 :
    Real.log 2 * nodeT 34 * nodeT 13 ≤
      Real.binEntropy (nodeX 34 * nodeX 13 + nodeF 34 * nodeF 13) := by
  have hp : Real.log ((123912269/400000000 : ℚ) : ℝ) ≤ ((-585945369983/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((276087731/400000000 : ℚ) : ℝ) ≤ ((-185372932977/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (123912269/400000000 : ℚ)) (a := (-585945369983/500000000000 : ℚ))
      (b := (-185372932977/500000000000 : ℚ)) (t := (20667611264071/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_14 :
    Real.log 2 * nodeT 34 * nodeT 14 ≤
      Real.binEntropy (nodeX 34 * nodeX 14 + nodeF 34 * nodeF 14) := by
  have hp : Real.log ((66721991/200000000 : ℚ) : ℝ) ≤ ((-274445691953/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((133278009/200000000 : ℚ) : ℝ) ≤ ((-405880126713/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (66721991/200000000 : ℚ)) (a := (-274445691953/250000000000 : ℚ))
      (b := (-405880126713/1000000000000 : ℚ)) (t := (21403799349977/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_15 :
    Real.log 2 * nodeT 34 * nodeT 15 ≤
      Real.binEntropy (nodeX 34 * nodeX 15 + nodeF 34 * nodeF 15) := by
  have hp : Real.log ((28595139/80000000 : ℚ) : ℝ) ≤ ((-41151595853/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((51404861/80000000 : ℚ) : ℝ) ≤ ((-55286736837/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (28595139/80000000 : ℚ)) (a := (-41151595853/40000000000 : ℚ))
      (b := (-55286736837/125000000000 : ℚ)) (t := (44140730233803/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_16 :
    Real.log 2 * nodeT 34 * nodeT 16 ≤
      Real.binEntropy (nodeX 34 * nodeX 16 + nodeF 34 * nodeF 16) := by
  have hp : Real.log ((9531713/25000000 : ℚ) : ℝ) ≤ ((-241062843797/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((15468287/25000000 : ℚ) : ℝ) ≤ ((-480083896857/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9531713/25000000 : ℚ)) (a := (-241062843797/250000000000 : ℚ))
      (b := (-480083896857/1000000000000 : ℚ)) (t := (9068071422953/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_17 :
    Real.log 2 * nodeT 34 * nodeT 17 ≤
      Real.binEntropy (nodeX 34 * nodeX 17 + nodeF 34 * nodeF 17) := by
  have hp : Real.log ((162039121/400000000 : ℚ) : ℝ) ≤ ((-903626753371/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((237960879/400000000 : ℚ) : ℝ) ≤ ((-519358260893/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (162039121/400000000 : ℚ)) (a := (-903626753371/1000000000000 : ℚ))
      (b := (-519358260893/1000000000000 : ℚ)) (t := (46411324330243/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_18 :
    Real.log 2 * nodeT 34 * nodeT 18 ≤
      Real.binEntropy (nodeX 34 * nodeX 18 + nodeF 34 * nodeF 18) := by
  have hp : Real.log ((85785417/200000000 : ℚ) : ℝ) ≤ ((-846468339531/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((114214583/200000000 : ℚ) : ℝ) ≤ ((-140059595113/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (85785417/200000000 : ℚ)) (a := (-846468339531/1000000000000 : ℚ))
      (b := (-140059595113/250000000000 : ℚ)) (t := (11839424217417/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_19 :
    Real.log 2 * nodeT 34 * nodeT 19 ≤
      Real.binEntropy (nodeX 34 * nodeX 19 + nodeF 34 * nodeF 19) := by
  have hp : Real.log ((181102547/400000000 : ℚ) : ℝ) ≤ ((-792401118261/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((218897453/400000000 : ℚ) : ℝ) ≤ ((-602861178093/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (181102547/400000000 : ℚ)) (a := (-792401118261/1000000000000 : ℚ))
      (b := (-602861178093/1000000000000 : ℚ)) (t := (9636579944827/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_20 :
    Real.log 2 * nodeT 34 * nodeT 20 ≤
      Real.binEntropy (nodeX 34 * nodeX 20 + nodeF 34 * nodeF 20) := by
  have hp : Real.log ((9531713/20000000 : ℚ) : ℝ) ≤ ((-741107823873/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((10468287/20000000 : ℚ) : ℝ) ≤ ((-647381872369/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9531713/20000000 : ℚ)) (a := (-741107823873/1000000000000 : ℚ))
      (b := (-647381872369/1000000000000 : ℚ)) (t := (9777959577239/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_21 :
    Real.log 2 * nodeT 34 * nodeT 21 ≤
      Real.binEntropy (nodeX 34 * nodeX 21 + nodeF 34 * nodeF 21) := by
  have hp : Real.log ((193702547/400000000 : ℚ) : ℝ) ≤ ((-362570413789/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((206297453/400000000 : ℚ) : ℝ) ≤ ((-662145473201/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (193702547/400000000 : ℚ)) (a := (-362570413789/500000000000 : ℚ))
      (b := (-662145473201/1000000000000 : ℚ)) (t := (24695220792259/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_22 :
    Real.log 2 * nodeT 34 * nodeT 22 ≤
      Real.binEntropy (nodeX 34 * nodeX 22 + nodeF 34 * nodeF 22) := by
  have hp : Real.log ((485790511/1000000000 : ℚ) : ℝ) ≤ ((-721977795331/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((514209489/1000000000 : ℚ) : ℝ) ≤ ((-83140566301/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (485790511/1000000000 : ℚ)) (a := (-721977795331/1000000000000 : ℚ))
      (b := (-83140566301/125000000000 : ℚ)) (t := (24734770689429/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_23 :
    Real.log 2 * nodeT 34 * nodeT 23 ≤
      Real.binEntropy (nodeX 34 * nodeX 23 + nodeF 34 * nodeF 23) := by
  have hp : Real.log ((244429399/500000000 : ℚ) : ℝ) ≤ ((-89460198481/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((255570601/500000000 : ℚ) : ℝ) ≤ ((-167777350523/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (244429399/500000000 : ℚ)) (a := (-89460198481/125000000000 : ℚ))
      (b := (-167777350523/250000000000 : ℚ)) (t := (6200998877361/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_24 :
    Real.log 2 * nodeT 34 * nodeT 24 ≤
      Real.binEntropy (nodeX 34 * nodeX 24 + nodeF 34 * nodeF 24) := by
  have hp : Real.log ((98385417/200000000 : ℚ) : ℝ) ≤ ((-709424774689/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((101614583/200000000 : ℚ) : ℝ) ≤ ((-169282577059/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (98385417/200000000 : ℚ)) (a := (-709424774689/1000000000000 : ℚ))
      (b := (-169282577059/250000000000 : ℚ)) (t := (49723355718939/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_25 :
    Real.log 2 * nodeT 34 * nodeT 25 ≤
      Real.binEntropy (nodeX 34 * nodeX 25 + nodeF 34 * nodeF 25) := by
  have hp : Real.log ((123748843/250000000 : ℚ) : ℝ) ≤ ((-703206865949/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((126251157/250000000 : ℚ) : ℝ) ≤ ((-683187685389/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (123748843/250000000 : ℚ)) (a := (-703206865949/1000000000000 : ℚ))
      (b := (-683187685389/1000000000000 : ℚ)) (t := (24906970241709/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_26 :
    Real.log 2 * nodeT 34 * nodeT 26 ≤
      Real.binEntropy (nodeX 34 * nodeX 26 + nodeF 34 * nodeF 26) := by
  have hp : Real.log ((498063659/1000000000 : ℚ) : ℝ) ≤ ((-348513690403/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((501936341/1000000000 : ℚ) : ℝ) ≤ ((-137856395617/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (498063659/1000000000 : ℚ)) (a := (-348513690403/500000000000 : ℚ))
      (b := (-137856395617/200000000000 : ℚ)) (t := (24942720148759/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_27 :
    Real.log 2 * nodeT 34 * nodeT 27 ≤
      Real.binEntropy (nodeX 34 * nodeX 27 + nodeF 34 * nodeF 27) := by
  have hp : Real.log ((199839121/400000000 : ℚ) : ℝ) ≤ ((-86743987407/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((200160879/400000000 : ℚ) : ℝ) ≤ ((-692343108909/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (199839121/400000000 : ℚ)) (a := (-86743987407/125000000000 : ℚ))
      (b := (-692343108909/1000000000000 : ℚ)) (t := (49914870221/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_28 :
    Real.log 2 * nodeT 34 * nodeT 28 ≤
      Real.binEntropy (nodeX 34 * nodeX 28 + nodeF 34 * nodeF 28) := by
  have hp : Real.log ((250565973/500000000 : ℚ) : ℝ) ≤ ((-690885847299/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((249434027/500000000 : ℚ) : ℝ) ≤ ((-347706819517/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (250565973/500000000 : ℚ)) (a := (-690885847299/1000000000000 : ℚ))
      (b := (-347706819517/500000000000 : ℚ)) (t := (24969140080067/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_29 :
    Real.log 2 * nodeT 34 * nodeT 29 ≤
      Real.binEntropy (nodeX 34 * nodeX 29 + nodeF 34 * nodeF 29) := by
  have hp : Real.log ((504200233/1000000000 : ℚ) : ℝ) ≤ ((-684781802107/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((495799767/1000000000 : ℚ) : ℝ) ≤ ((-28063325173/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (504200233/1000000000 : ℚ)) (a := (-684781802107/1000000000000 : ℚ))
      (b := (-28063325173/40000000000 : ℚ)) (t := (4997452006591/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_30 :
    Real.log 2 * nodeT 34 * nodeT 30 ≤
      Real.binEntropy (nodeX 34 * nodeX 30 + nodeF 34 * nodeF 30) := by
  have hp : Real.log ((50401906489563/100000000000000 : ℚ) : ℝ) ≤ ((-685141184449/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49598093510437/100000000000000 : ℚ) : ℝ) ≤ ((-350608895141/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50401906489563/100000000000000 : ℚ)) (a := (-685141184449/1000000000000 : ℚ))
      (b := (-350608895141/500000000000 : ℚ)) (t := (24994690013637/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_31 :
    Real.log 2 * nodeT 34 * nodeT 31 ≤
      Real.binEntropy (nodeX 34 * nodeX 31 + nodeF 34 * nodeF 31) := by
  have hp : Real.log ((50312591810023/100000000000000 : ℚ) : ℝ) ≤ ((-171728701503/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49687408189977/100000000000000 : ℚ) : ℝ) ≤ ((-699418641321/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50312591810023/100000000000000 : ℚ)) (a := (-171728701503/250000000000 : ℚ))
      (b := (-699418641321/1000000000000 : ℚ)) (t := (390593984453/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_32 :
    Real.log 2 * nodeT 34 * nodeT 32 ≤
      Real.binEntropy (nodeX 34 * nodeX 32 + nodeF 34 * nodeF 32) := by
  have hp : Real.log ((12555820090549/25000000000000 : ℚ) : ℝ) ≤ ((-86086439319/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12444179909451/25000000000000 : ℚ) : ℝ) ≤ ((-87202848551/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12555820090549/25000000000000 : ℚ)) (a := (-86086439319/125000000000 : ℚ))
      (b := (-87202848551/125000000000 : ℚ)) (t := (249994350013/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_33 :
    Real.log 2 * nodeT 34 * nodeT 33 ≤
      Real.binEntropy (nodeX 34 * nodeX 33 + nodeF 34 * nodeF 33) := by
  have hp : Real.log ((50178626254139/100000000000000 : ℚ) : ℝ) ≤ ((-689581021783/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49821373745861/100000000000000 : ℚ) : ℝ) ≤ ((-348363051173/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50178626254139/100000000000000 : ℚ)) (a := (-689581021783/1000000000000 : ℚ))
      (b := (-348363051173/500000000000 : ℚ)) (t := (24999730000533/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_34_34 :
    Real.log 2 * nodeT 34 * nodeT 34 ≤
      Real.binEntropy (nodeX 34 * nodeX 34 + nodeF 34 * nodeF 34) := by
  have hp : Real.log ((50133968914369/100000000000000 : ℚ) : ℝ) ≤ ((-172617846351/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49866031085631/100000000000000 : ℚ) : ℝ) ≤ ((-695830154803/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50133968914369/100000000000000 : ℚ)) (a := (-172617846351/250000000000 : ℚ))
      (b := (-695830154803/1000000000000 : ℚ)) (t := (24999870000169/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_34 (j : ℕ) (hj : j ≤ 34) :
    Real.log 2 * nodeT 34 * nodeT j ≤
      Real.binEntropy (nodeX 34 * nodeX j + nodeF 34 * nodeF j) := by
  interval_cases j
  · exact pair_34_00
  · exact pair_34_01
  · exact pair_34_02
  · exact pair_34_03
  · exact pair_34_04
  · exact pair_34_05
  · exact pair_34_06
  · exact pair_34_07
  · exact pair_34_08
  · exact pair_34_09
  · exact pair_34_10
  · exact pair_34_11
  · exact pair_34_12
  · exact pair_34_13
  · exact pair_34_14
  · exact pair_34_15
  · exact pair_34_16
  · exact pair_34_17
  · exact pair_34_18
  · exact pair_34_19
  · exact pair_34_20
  · exact pair_34_21
  · exact pair_34_22
  · exact pair_34_23
  · exact pair_34_24
  · exact pair_34_25
  · exact pair_34_26
  · exact pair_34_27
  · exact pair_34_28
  · exact pair_34_29
  · exact pair_34_30
  · exact pair_34_31
  · exact pair_34_32
  · exact pair_34_33
  · exact pair_34_34

end Frankl.Certificate
