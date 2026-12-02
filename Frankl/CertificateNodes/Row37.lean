import Frankl.CertificateNodes.Row35

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_37_00 :
    Real.log 2 * nodeT 37 * nodeT 0 ≤
      Real.binEntropy (nodeX 37 * nodeX 0 + nodeF 37 * nodeF 0) := by
  have h : 0 ≤ nodeX 37 * nodeX 0 + nodeF 37 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 37 * nodeX 0 + nodeF 37 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_37_01 :
    Real.log 2 * nodeT 37 * nodeT 1 ≤
      Real.binEntropy (nodeX 37 * nodeX 1 + nodeF 37 * nodeF 1) := by
  have hp : Real.log ((366559/16000000 : ℚ) : ℝ) ≤ ((-3776184510583/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((15633441/16000000 : ℚ) : ℝ) ≤ ((-11588224241/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (366559/16000000 : ℚ)) (a := (-3776184510583/1000000000000 : ℚ))
      (b := (-11588224241/500000000000 : ℚ)) (t := (147144617423/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_02 :
    Real.log 2 * nodeT 37 * nodeT 2 ≤
      Real.binEntropy (nodeX 37 * nodeX 2 + nodeF 37 * nodeF 2) := by
  have hp : Real.log ((366559/8000000 : ℚ) : ℝ) ≤ ((-3083037330023/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((7633441/8000000 : ℚ) : ℝ) ≤ ((-1172570377/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (366559/8000000 : ℚ)) (a := (-3083037330023/1000000000000 : ℚ))
      (b := (-1172570377/25000000000 : ℚ)) (t := (83244783563/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_03 :
    Real.log 2 * nodeT 37 * nodeT 3 ≤
      Real.binEntropy (nodeX 37 * nodeX 3 + nodeF 37 * nodeF 3) := by
  have hp : Real.log ((1099677/16000000 : ℚ) : ℝ) ≤ ((-535514444383/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((14900323/16000000 : ℚ) : ℝ) ≤ ((-71205831667/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1099677/16000000 : ℚ)) (a := (-535514444383/200000000000 : ℚ))
      (b := (-71205831667/1000000000000 : ℚ)) (t := (1491391122373/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_04 :
    Real.log 2 * nodeT 37 * nodeT 4 ≤
      Real.binEntropy (nodeX 37 * nodeX 4 + nodeF 37 * nodeF 4) := by
  have hp : Real.log ((366559/4000000 : ℚ) : ℝ) ≤ ((-2389890149463/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((3633441/4000000 : ℚ) : ℝ) ≤ ((-96114227961/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (366559/4000000 : ℚ)) (a := (-2389890149463/1000000000000 : ℚ))
      (b := (-96114227961/1000000000000 : ℚ)) (t := (9402120554423/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_05 :
    Real.log 2 * nodeT 37 * nodeT 5 ≤
      Real.binEntropy (nodeX 37 * nodeX 5 + nodeF 37 * nodeF 5) := by
  have hp : Real.log ((366559/3200000 : ℚ) : ℝ) ≤ ((-2166746598149/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2833441/3200000 : ℚ) : ℝ) ≤ ((-7603683481/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (366559/3200000 : ℚ)) (a := (-2166746598149/1000000000000 : ℚ))
      (b := (-7603683481/62500000000 : ℚ)) (t := (1399711360741/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_06 :
    Real.log 2 * nodeT 37 * nodeT 6 ≤
      Real.binEntropy (nodeX 37 * nodeX 6 + nodeF 37 * nodeF 6) := by
  have hp : Real.log ((1099677/8000000 : ℚ) : ℝ) ≤ ((-396885008271/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6900323/8000000 : ℚ) : ℝ) ≤ ((-5914932783/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1099677/8000000 : ℚ)) (a := (-396885008271/200000000000 : ℚ))
      (b := (-5914932783/40000000000 : ℚ)) (t := (6431898277021/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_07 :
    Real.log 2 * nodeT 37 * nodeT 7 ≤
      Real.binEntropy (nodeX 37 * nodeX 7 + nodeF 37 * nodeF 7) := by
  have hp : Real.log ((2565913/16000000 : ℚ) : ℝ) ≤ ((-228784295191/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((13434087/16000000 : ℚ) : ℝ) ≤ ((-174793439307/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2565913/16000000 : ℚ)) (a := (-228784295191/125000000000 : ℚ))
      (b := (-174793439307/1000000000000 : ℚ)) (t := (14413217525537/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_08 :
    Real.log 2 * nodeT 37 * nodeT 8 ≤
      Real.binEntropy (nodeX 37 * nodeX 8 + nodeF 37 * nodeF 8) := by
  have hp : Real.log ((366559/2000000 : ℚ) : ℝ) ≤ ((-1696742968903/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1633441/2000000 : ℚ) : ℝ) ≤ ((-202458347913/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (366559/2000000 : ℚ)) (a := (-1696742968903/1000000000000 : ℚ))
      (b := (-202458347913/1000000000000 : ℚ)) (t := (15794593933949/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_09 :
    Real.log 2 * nodeT 37 * nodeT 9 ≤
      Real.binEntropy (nodeX 37 * nodeX 9 + nodeF 37 * nodeF 9) := by
  have hp : Real.log ((3299031/16000000 : ℚ) : ℝ) ≤ ((-1578959933247/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12700969/16000000 : ℚ) : ℝ) ≤ ((-23091043247/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3299031/16000000 : ℚ)) (a := (-1578959933247/1000000000000 : ℚ))
      (b := (-23091043247/100000000000 : ℚ)) (t := (33893816875847/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_10 :
    Real.log 2 * nodeT 37 * nodeT 10 ≤
      Real.binEntropy (nodeX 37 * nodeX 10 + nodeF 37 * nodeF 10) := by
  have hp : Real.log ((366559/1600000 : ℚ) : ℝ) ≤ ((-1473599417589/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1233441/1600000 : ℚ) : ℝ) ≤ ((-260195804773/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (366559/1600000 : ℚ)) (a := (-1473599417589/1000000000000 : ℚ))
      (b := (-260195804773/1000000000000 : ℚ)) (t := (18003538190679/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_11 :
    Real.log 2 * nodeT 37 * nodeT 11 ≤
      Real.binEntropy (nodeX 37 * nodeX 11 + nodeF 37 * nodeF 11) := by
  have hp : Real.log ((4032149/16000000 : ℚ) : ℝ) ≤ ((-275657847557/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11967851/16000000 : ℚ) : ℝ) ≤ ((-72591187737/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4032149/16000000 : ℚ)) (a := (-275657847557/200000000000 : ℚ))
      (b := (-72591187737/250000000000 : ℚ)) (t := (37944016345301/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_12 :
    Real.log 2 * nodeT 37 * nodeT 12 ≤
      Real.binEntropy (nodeX 37 * nodeX 12 + nodeF 37 * nodeF 12) := by
  have hp : Real.log ((1099677/4000000 : ℚ) : ℝ) ≤ ((-258255572159/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2900323/4000000 : ℚ) : ℝ) ≤ ((-40184031377/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1099677/4000000 : ℚ)) (a := (-258255572159/200000000000 : ℚ))
      (b := (-40184031377/125000000000 : ℚ)) (t := (39716761736151/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_13 :
    Real.log 2 * nodeT 37 * nodeT 13 ≤
      Real.binEntropy (nodeX 37 * nodeX 13 + nodeF 37 * nodeF 13) := by
  have hp : Real.log ((4765267/16000000 : ℚ) : ℝ) ≤ ((-605617576561/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11234733/16000000 : ℚ) : ℝ) ≤ ((-353578581901/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4765267/16000000 : ℚ)) (a := (-605617576561/500000000000 : ℚ))
      (b := (-353578581901/1000000000000 : ℚ)) (t := (20667611264071/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_14 :
    Real.log 2 * nodeT 37 * nodeT 14 ≤
      Real.binEntropy (nodeX 37 * nodeX 14 + nodeF 37 * nodeF 14) := by
  have hp : Real.log ((2565913/8000000 : ℚ) : ℝ) ≤ ((-142140897621/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((5434087/8000000 : ℚ) : ℝ) ≤ ((-77350004099/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2565913/8000000 : ℚ)) (a := (-142140897621/125000000000 : ℚ))
      (b := (-77350004099/200000000000 : ℚ)) (t := (21403799349977/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_15 :
    Real.log 2 * nodeT 37 * nodeT 15 ≤
      Real.binEntropy (nodeX 37 * nodeX 15 + nodeF 37 * nodeF 15) := by
  have hp : Real.log ((1099677/3200000 : ℚ) : ℝ) ≤ ((-1068134309481/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2100323/3200000 : ℚ) : ℝ) ≤ ((-26316229211/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1099677/3200000 : ℚ)) (a := (-1068134309481/1000000000000 : ℚ))
      (b := (-26316229211/62500000000 : ℚ)) (t := (44140730233803/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_16 :
    Real.log 2 * nodeT 37 * nodeT 16 ≤
      Real.binEntropy (nodeX 37 * nodeX 16 + nodeF 37 * nodeF 16) := by
  have hp : Real.log ((366559/1000000 : ℚ) : ℝ) ≤ ((-125449473543/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((633441/1000000 : ℚ) : ℝ) ≤ ((-456588416941/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (366559/1000000 : ℚ)) (a := (-125449473543/125000000000 : ℚ))
      (b := (-456588416941/1000000000000 : ℚ)) (t := (9068071422953/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_17 :
    Real.log 2 * nodeT 37 * nodeT 17 ≤
      Real.binEntropy (nodeX 37 * nodeX 17 + nodeF 37 * nodeF 17) := by
  have hp : Real.log ((6231503/16000000 : ℚ) : ℝ) ≤ ((-942971166527/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((9768497/16000000 : ℚ) : ℝ) ≤ ((-61678263287/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6231503/16000000 : ℚ)) (a := (-942971166527/1000000000000 : ℚ))
      (b := (-61678263287/125000000000 : ℚ)) (t := (46411324330243/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_18 :
    Real.log 2 * nodeT 37 * nodeT 18 ≤
      Real.binEntropy (nodeX 37 * nodeX 18 + nodeF 37 * nodeF 18) := by
  have hp : Real.log ((3299031/8000000 : ℚ) : ℝ) ≤ ((-885812752687/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((4700969/8000000 : ℚ) : ℝ) ≤ ((-265836441999/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3299031/8000000 : ℚ)) (a := (-885812752687/1000000000000 : ℚ))
      (b := (-265836441999/500000000000 : ℚ)) (t := (11839424217417/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_19 :
    Real.log 2 * nodeT 37 * nodeT 19 ≤
      Real.binEntropy (nodeX 37 * nodeX 19 + nodeF 37 * nodeF 19) := by
  have hp : Real.log ((6964621/16000000 : ℚ) : ℝ) ≤ ((-831745531417/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((9035379/16000000 : ℚ) : ℝ) ≤ ((-142860212773/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6964621/16000000 : ℚ)) (a := (-831745531417/1000000000000 : ℚ))
      (b := (-142860212773/250000000000 : ℚ)) (t := (9636579944827/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_20 :
    Real.log 2 * nodeT 37 * nodeT 20 ≤
      Real.binEntropy (nodeX 37 * nodeX 20 + nodeF 37 * nodeF 20) := by
  have hp : Real.log ((366559/800000 : ℚ) : ℝ) ≤ ((-780452237029/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((433441/800000 : ℚ) : ℝ) ≤ ((-306428021103/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (366559/800000 : ℚ)) (a := (-780452237029/1000000000000 : ℚ))
      (b := (-306428021103/500000000000 : ℚ)) (t := (9777959577239/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_21 :
    Real.log 2 * nodeT 37 * nodeT 21 ≤
      Real.binEntropy (nodeX 37 * nodeX 21 + nodeF 37 * nodeF 21) := by
  have hp : Real.log ((7492621/16000000 : ℚ) : ℝ) ≤ ((-30346802107/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((8507379/16000000 : ℚ) : ℝ) ≤ ((-631654817689/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7492621/16000000 : ℚ)) (a := (-30346802107/40000000000 : ℚ))
      (b := (-631654817689/1000000000000 : ℚ)) (t := (24695220792259/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_22 :
    Real.log 2 * nodeT 37 * nodeT 22 ≤
      Real.binEntropy (nodeX 37 * nodeX 22 + nodeF 37 * nodeF 22) := by
  have hp : Real.log ((18812273/40000000 : ℚ) : ℝ) ≤ ((-754369978119/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((21187727/40000000 : ℚ) : ℝ) ≤ ((-635457355163/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (18812273/40000000 : ℚ)) (a := (-754369978119/1000000000000 : ℚ))
      (b := (-635457355163/1000000000000 : ℚ)) (t := (24734770689429/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_23 :
    Real.log 2 * nodeT 37 * nodeT 23 ≤
      Real.binEntropy (nodeX 37 * nodeX 23 + nodeF 37 * nodeF 23) := by
  have hp : Real.log ((9486857/20000000 : ℚ) : ℝ) ≤ ((-745824906511/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((10513143/20000000 : ℚ) : ℝ) ≤ ((-643106084843/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9486857/20000000 : ℚ)) (a := (-745824906511/1000000000000 : ℚ))
      (b := (-643106084843/1000000000000 : ℚ)) (t := (6200998877361/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_24 :
    Real.log 2 * nodeT 37 * nodeT 24 ≤
      Real.binEntropy (nodeX 37 * nodeX 24 + nodeF 37 * nodeF 24) := by
  have hp : Real.log ((3827031/8000000 : ℚ) : ℝ) ≤ ((-368676117463/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((4172969/8000000 : ℚ) : ℝ) ≤ ((-650813768803/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3827031/8000000 : ℚ)) (a := (-368676117463/500000000000 : ℚ))
      (b := (-650813768803/1000000000000 : ℚ)) (t := (49723355718939/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_25 :
    Real.log 2 * nodeT 37 * nodeT 25 ≤
      Real.binEntropy (nodeX 37 * nodeX 25 + nodeF 37 * nodeF 25) := by
  have hp : Real.log ((4824149/10000000 : ℚ) : ℝ) ≤ ((-182237686703/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((5175851/10000000 : ℚ) : ℝ) ≤ ((-329290661457/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4824149/10000000 : ℚ)) (a := (-182237686703/250000000000 : ℚ))
      (b := (-329290661457/500000000000 : ℚ)) (t := (24906970241709/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_26 :
    Real.log 2 * nodeT 37 * nodeT 26 ≤
      Real.binEntropy (nodeX 37 * nodeX 26 + nodeF 37 * nodeF 26) := by
  have hp : Real.log ((19458037/40000000 : ℚ) : ℝ) ≤ ((-180154814007/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((20541963/40000000 : ℚ) : ℝ) ≤ ((-166602421139/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19458037/40000000 : ℚ)) (a := (-180154814007/250000000000 : ℚ))
      (b := (-166602421139/250000000000 : ℚ)) (t := (24942720148759/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_27 :
    Real.log 2 * nodeT 37 * nodeT 27 ≤
      Real.binEntropy (nodeX 37 * nodeX 27 + nodeF 37 * nodeF 27) := by
  have hp : Real.log ((7815503/16000000 : ℚ) : ℝ) ≤ ((-71647939703/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((8184497/16000000 : ℚ) : ℝ) ≤ ((-670346967181/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7815503/16000000 : ℚ)) (a := (-71647939703/100000000000 : ℚ))
      (b := (-670346967181/1000000000000 : ℚ)) (t := (49914870221/50000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_28 :
    Real.log 2 * nodeT 37 * nodeT 28 ≤
      Real.binEntropy (nodeX 37 * nodeX 28 + nodeF 37 * nodeF 28) := by
  have hp : Real.log ((9809739/20000000 : ℚ) : ℝ) ≤ ((-89044575729/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((10190261/20000000 : ℚ) : ℝ) ≤ ((-674299813297/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9809739/20000000 : ℚ)) (a := (-89044575729/125000000000 : ℚ))
      (b := (-674299813297/1000000000000 : ℚ)) (t := (24969140080067/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_29 :
    Real.log 2 * nodeT 37 * nodeT 29 ≤
      Real.binEntropy (nodeX 37 * nodeX 29 + nodeF 37 * nodeF 29) := by
  have hp : Real.log ((19780919/40000000 : ℚ) : ℝ) ≤ ((-704161667923/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((20219081/40000000 : ℚ) : ℝ) ≤ ((-1705631729/2500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19780919/40000000 : ℚ)) (a := (-704161667923/1000000000000 : ℚ))
      (b := (-1705631729/2500000000 : ℚ)) (t := (4997452006591/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_30 :
    Real.log 2 * nodeT 37 * nodeT 30 ≤
      Real.binEntropy (nodeX 37 * nodeX 30 + nodeF 37 * nodeF 30) := by
  have hp : Real.log ((1983923795109/4000000000000 : ℚ) : ℝ) ≤ ((-140243552543/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2016076204891/4000000000000 : ℚ) : ℝ) ≤ ((-685141211577/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1983923795109/4000000000000 : ℚ)) (a := (-140243552543/200000000000 : ℚ))
      (b := (-685141211577/1000000000000 : ℚ)) (t := (24994690013637/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_31 :
    Real.log 2 * nodeT 37 * nodeT 31 ≤
      Real.binEntropy (nodeX 37 * nodeX 31 + nodeF 37 * nodeF 31) := by
  have hp : Real.log ((1987496212889/4000000000000 : ℚ) : ℝ) ≤ ((-699418699037/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2012503787111/4000000000000 : ℚ) : ℝ) ≤ ((-686914749013/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1987496212889/4000000000000 : ℚ)) (a := (-699418699037/1000000000000 : ℚ))
      (b := (-686914749013/1000000000000 : ℚ)) (t := (390593984453/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_32 :
    Real.log 2 * nodeT 37 * nodeT 32 ≤
      Real.binEntropy (nodeX 37 * nodeX 32 + nodeF 37 * nodeF 32) := by
  have hp : Real.log ((497767183307/1000000000000 : ℚ) : ℝ) ≤ ((-697622814667/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((502232816693/1000000000000 : ℚ) : ℝ) ≤ ((-344345744263/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (497767183307/1000000000000 : ℚ)) (a := (-697622814667/1000000000000 : ℚ))
      (b := (-344345744263/500000000000 : ℚ)) (t := (249994350013/250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_33 :
    Real.log 2 * nodeT 37 * nodeT 33 ≤
      Real.binEntropy (nodeX 37 * nodeX 33 + nodeF 37 * nodeF 33) := by
  have hp : Real.log ((1992855044677/4000000000000 : ℚ) : ℝ) ≤ ((-139345210951/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2007144955323/4000000000000 : ℚ) : ℝ) ≤ ((-172395267259/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1992855044677/4000000000000 : ℚ)) (a := (-139345210951/200000000000 : ℚ))
      (b := (-172395267259/250000000000 : ℚ)) (t := (24999730000533/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_34 :
    Real.log 2 * nodeT 37 * nodeT 34 ≤
      Real.binEntropy (nodeX 37 * nodeX 34 + nodeF 37 * nodeF 34) := by
  have hp : Real.log ((1994641253567/4000000000000 : ℚ) : ℝ) ≤ ((-347915074859/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2005358746433/4000000000000 : ℚ) : ℝ) ≤ ((-690471390461/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1994641253567/4000000000000 : ℚ)) (a := (-347915074859/500000000000 : ℚ))
      (b := (-690471390461/1000000000000 : ℚ)) (t := (24999870000169/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_35 :
    Real.log 2 * nodeT 37 * nodeT 35 ≤
      Real.binEntropy (nodeX 37 * nodeX 35 + nodeF 37 * nodeF 35) := by
  have hp : Real.log ((999106886953/2000000000000 : ℚ) : ℝ) ≤ ((-694040692667/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1000893113047/2000000000000 : ℚ) : ℝ) ≤ ((-346127233049/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (999106886953/2000000000000 : ℚ)) (a := (-694040692667/1000000000000 : ℚ))
      (b := (-346127233049/500000000000 : ℚ)) (t := (49999865000013/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_36 :
    Real.log 2 * nodeT 37 * nodeT 36 ≤
      Real.binEntropy (nodeX 37 * nodeX 36 + nodeF 37 * nodeF 36) := by
  have hp : Real.log ((1000893095843/2000000000000 : ℚ) : ℝ) ≤ ((-346127241643/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((999106904157/2000000000000 : ℚ) : ℝ) ≤ ((-694040675447/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1000893095843/2000000000000 : ℚ)) (a := (-346127241643/500000000000 : ℚ))
      (b := (-694040675447/1000000000000 : ℚ)) (t := (49999865000013/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_37_37 :
    Real.log 2 * nodeT 37 * nodeT 37 ≤
      Real.binEntropy (nodeX 37 * nodeX 37 + nodeF 37 * nodeF 37) := by
  have hp : Real.log ((80214348481/160000000000 : ℚ) : ℝ) ≤ ((-690471407619/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((79785651519/160000000000 : ℚ) : ℝ) ≤ ((-173957533117/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (80214348481/160000000000 : ℚ)) (a := (-690471407619/1000000000000 : ℚ))
      (b := (-173957533117/250000000000 : ℚ)) (t := (24999870000169/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_37 (j : ℕ) (hj : j ≤ 37) :
    Real.log 2 * nodeT 37 * nodeT j ≤
      Real.binEntropy (nodeX 37 * nodeX j + nodeF 37 * nodeF j) := by
  interval_cases j
  · exact pair_37_00
  · exact pair_37_01
  · exact pair_37_02
  · exact pair_37_03
  · exact pair_37_04
  · exact pair_37_05
  · exact pair_37_06
  · exact pair_37_07
  · exact pair_37_08
  · exact pair_37_09
  · exact pair_37_10
  · exact pair_37_11
  · exact pair_37_12
  · exact pair_37_13
  · exact pair_37_14
  · exact pair_37_15
  · exact pair_37_16
  · exact pair_37_17
  · exact pair_37_18
  · exact pair_37_19
  · exact pair_37_20
  · exact pair_37_21
  · exact pair_37_22
  · exact pair_37_23
  · exact pair_37_24
  · exact pair_37_25
  · exact pair_37_26
  · exact pair_37_27
  · exact pair_37_28
  · exact pair_37_29
  · exact pair_37_30
  · exact pair_37_31
  · exact pair_37_32
  · exact pair_37_33
  · exact pair_37_34
  · exact pair_37_35
  · exact pair_37_36
  · exact pair_37_37

end Frankl.Certificate
