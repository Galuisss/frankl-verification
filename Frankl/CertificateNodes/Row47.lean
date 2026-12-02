import Frankl.CertificateNodes.Row45

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_47_00 :
    Real.log 2 * nodeT 47 * nodeT 0 ≤
      Real.binEntropy (nodeX 47 * nodeX 0 + nodeF 47 * nodeF 0) := by
  have h : 0 ≤ nodeX 47 * nodeX 0 + nodeF 47 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 47 * nodeX 0 + nodeF 47 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_47_01 :
    Real.log 2 * nodeT 47 * nodeT 1 ≤
      Real.binEntropy (nodeX 47 * nodeX 1 + nodeF 47 * nodeF 1) := by
  have hp : Real.log ((8183341/400000000 : ℚ) : ℝ) ≤ ((-3889364044669/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((391816659/400000000 : ℚ) : ℝ) ≤ ((-5167630839/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8183341/400000000 : ℚ)) (a := (-3889364044669/1000000000000 : ℚ))
      (b := (-5167630839/250000000000 : ℚ)) (t := (73264760947/625000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_02 :
    Real.log 2 * nodeT 47 * nodeT 2 ≤
      Real.binEntropy (nodeX 47 * nodeX 2 + nodeF 47 * nodeF 2) := by
  have hp : Real.log ((8183341/200000000 : ℚ) : ℝ) ≤ ((-3196216864109/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((191816659/200000000 : ℚ) : ℝ) ≤ ((-41777351767/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8183341/200000000 : ℚ)) (a := (-3196216864109/1000000000000 : ℚ))
      (b := (-41777351767/1000000000000 : ℚ)) (t := (41448401407/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_03 :
    Real.log 2 * nodeT 47 * nodeT 3 ≤
      Real.binEntropy (nodeX 47 * nodeX 3 + nodeF 47 * nodeF 3) := by
  have hp : Real.log ((24550023/400000000 : ℚ) : ℝ) ≤ ((-2790751756001/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((375449977/400000000 : ℚ) : ℝ) ≤ ((-31669650909/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24550023/400000000 : ℚ)) (a := (-2790751756001/1000000000000 : ℚ))
      (b := (-31669650909/500000000000 : ℚ)) (t := (742578396497/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_04 :
    Real.log 2 * nodeT 47 * nodeT 4 ≤
      Real.binEntropy (nodeX 47 * nodeX 4 + nodeF 47 * nodeF 4) := by
  have hp : Real.log ((8183341/100000000 : ℚ) : ℝ) ≤ ((-2503069683549/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((91816659/100000000 : ℚ) : ℝ) ≤ ((-42688217117/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8183341/100000000 : ℚ)) (a := (-2503069683549/1000000000000 : ℚ))
      (b := (-42688217117/500000000000 : ℚ)) (t := (4681408853947/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_05 :
    Real.log 2 * nodeT 47 * nodeT 5 ≤
      Real.binEntropy (nodeX 47 * nodeX 5 + nodeF 47 * nodeF 5) := by
  have hp : Real.log ((8183341/80000000 : ℚ) : ℝ) ≤ ((-455985226447/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((71816659/80000000 : ℚ) : ℝ) ≤ ((-10791016603/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8183341/80000000 : ℚ)) (a := (-455985226447/200000000000 : ℚ))
      (b := (-10791016603/100000000000 : ℚ)) (t := (696930136049/1562500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_06 :
    Real.log 2 * nodeT 47 * nodeT 6 ≤
      Real.binEntropy (nodeX 47 * nodeX 6 + nodeF 47 * nodeF 6) := by
  have hp : Real.log ((24550023/200000000 : ℚ) : ℝ) ≤ ((-2097604575441/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((175449977/200000000 : ℚ) : ℝ) ≤ ((-130963395607/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24550023/200000000 : ℚ)) (a := (-2097604575441/1000000000000 : ℚ))
      (b := (-130963395607/1000000000000 : ℚ)) (t := (3202505792969/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_07 :
    Real.log 2 * nodeT 47 * nodeT 7 ≤
      Real.binEntropy (nodeX 47 * nodeX 7 + nodeF 47 * nodeF 7) := by
  have hp : Real.log ((57283387/400000000 : ℚ) : ℝ) ≤ ((-971726947807/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((342716613/400000000 : ℚ) : ℝ) ≤ ((-154560642597/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (57283387/400000000 : ℚ)) (a := (-971726947807/500000000000 : ℚ))
      (b := (-154560642597/1000000000000 : ℚ)) (t := (7176483618493/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_08 :
    Real.log 2 * nodeT 47 * nodeT 8 ≤
      Real.binEntropy (nodeX 47 * nodeX 8 + nodeF 47 * nodeF 8) := by
  have hp : Real.log ((8183341/50000000 : ℚ) : ℝ) ≤ ((-1809922502989/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((41816659/50000000 : ℚ) : ℝ) ≤ ((-8936410231/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8183341/50000000 : ℚ)) (a := (-1809922502989/1000000000000 : ℚ))
      (b := (-8936410231/50000000000 : ℚ)) (t := (7864284600361/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_09 :
    Real.log 2 * nodeT 47 * nodeT 9 ≤
      Real.binEntropy (nodeX 47 * nodeX 9 + nodeF 47 * nodeF 9) := by
  have hp : Real.log ((73650069/400000000 : ℚ) : ℝ) ≤ ((-1692139467333/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((326349931/400000000 : ℚ) : ℝ) ≤ ((-203494333453/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (73650069/400000000 : ℚ)) (a := (-1692139467333/1000000000000 : ℚ))
      (b := (-203494333453/1000000000000 : ℚ)) (t := (16876066787083/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_10 :
    Real.log 2 * nodeT 47 * nodeT 10 ≤
      Real.binEntropy (nodeX 47 * nodeX 10 + nodeF 47 * nodeF 10) := by
  have hp : Real.log ((8183341/40000000 : ℚ) : ℝ) ≤ ((-63471158067/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((31816659/40000000 : ℚ) : ℝ) ≤ ((-228889433571/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8183341/40000000 : ℚ)) (a := (-63471158067/40000000000 : ℚ))
      (b := (-228889433571/1000000000000 : ℚ)) (t := (8964139802331/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_11 :
    Real.log 2 * nodeT 47 * nodeT 11 ≤
      Real.binEntropy (nodeX 47 * nodeX 11 + nodeF 47 * nodeF 11) := by
  have hp : Real.log ((90016751/400000000 : ℚ) : ℝ) ≤ ((-1491468771871/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((309983249/400000000 : ℚ) : ℝ) ≤ ((-254946286569/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (90016751/400000000 : ℚ)) (a := (-1491468771871/1000000000000 : ℚ))
      (b := (-254946286569/1000000000000 : ℚ)) (t := (18892701177889/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_12 :
    Real.log 2 * nodeT 47 * nodeT 12 ≤
      Real.binEntropy (nodeX 47 * nodeX 12 + nodeF 47 * nodeF 12) := by
  have hp : Real.log ((24550023/100000000 : ℚ) : ℝ) ≤ ((-1404457394881/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((75449977/100000000 : ℚ) : ℝ) ≤ ((-35212538201/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24550023/100000000 : ℚ)) (a := (-1404457394881/1000000000000 : ℚ))
      (b := (-35212538201/125000000000 : ℚ)) (t := (19775368648539/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_13 :
    Real.log 2 * nodeT 47 * nodeT 13 ≤
      Real.binEntropy (nodeX 47 * nodeX 13 + nodeF 47 * nodeF 13) := by
  have hp : Real.log ((106383433/400000000 : ℚ) : ℝ) ≤ ((-1324414687207/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((293616567/400000000 : ℚ) : ℝ) ≤ ((-77297456211/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (106383433/400000000 : ℚ)) (a := (-1324414687207/1000000000000 : ℚ))
      (b := (-77297456211/250000000000 : ℚ)) (t := (10290608145419/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_14 :
    Real.log 2 * nodeT 47 * nodeT 14 ≤
      Real.binEntropy (nodeX 47 * nodeX 14 + nodeF 47 * nodeF 14) := by
  have hp : Real.log ((57283387/200000000 : ℚ) : ℝ) ≤ ((-625153357527/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((142716613/200000000 : ℚ) : ℝ) ≤ ((-337456429777/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (57283387/200000000 : ℚ)) (a := (-625153357527/500000000000 : ℚ))
      (b := (-337456429777/1000000000000 : ℚ)) (t := (10657163477653/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_15 :
    Real.log 2 * nodeT 47 * nodeT 15 ≤
      Real.binEntropy (nodeX 47 * nodeX 15 + nodeF 47 * nodeF 15) := by
  have hp : Real.log ((24550023/80000000 : ℚ) : ℝ) ≤ ((-1181313843567/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((55449977/80000000 : ℚ) : ℝ) ≤ ((-183272667831/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24550023/80000000 : ℚ)) (a := (-1181313843567/1000000000000 : ℚ))
      (b := (-183272667831/500000000000 : ℚ)) (t := (21978106336767/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_16 :
    Real.log 2 * nodeT 47 * nodeT 16 ≤
      Real.binEntropy (nodeX 47 * nodeX 16 + nodeF 47 * nodeF 16) := by
  have hp : Real.log ((8183341/25000000 : ℚ) : ℝ) ≤ ((-1116775322429/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((16816659/25000000 : ℚ) : ℝ) ≤ ((-39650582263/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8183341/25000000 : ℚ)) (a := (-1116775322429/1000000000000 : ℚ))
      (b := (-39650582263/100000000000 : ℚ)) (t := (4515082486117/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_17 :
    Real.log 2 * nodeT 47 * nodeT 17 ≤
      Real.binEntropy (nodeX 47 * nodeX 17 + nodeF 47 * nodeF 17) := by
  have hp : Real.log ((139116797/400000000 : ℚ) : ℝ) ≤ ((-1056150700613/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((260883203/400000000 : ℚ) : ℝ) ≤ ((-427391738023/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (139116797/400000000 : ℚ)) (a := (-1056150700613/1000000000000 : ℚ))
      (b := (-427391738023/1000000000000 : ℚ)) (t := (23108657603927/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_18 :
    Real.log 2 * nodeT 47 * nodeT 18 ≤
      Real.binEntropy (nodeX 47 * nodeX 18 + nodeF 47 * nodeF 18) := by
  have hp : Real.log ((73650069/200000000 : ℚ) : ℝ) ≤ ((-998992286773/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((126349931/200000000 : ℚ) : ℝ) ≤ ((-459262078813/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (73650069/200000000 : ℚ)) (a := (-998992286773/1000000000000 : ℚ))
      (b := (-459262078813/1000000000000 : ℚ)) (t := (5894966463813/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_19 :
    Real.log 2 * nodeT 47 * nodeT 19 ≤
      Real.binEntropy (nodeX 47 * nodeX 19 + nodeF 47 * nodeF 19) := by
  have hp : Real.log ((155483479/400000000 : ℚ) : ℝ) ≤ ((-944925065503/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((244516521/400000000 : ℚ) : ℝ) ≤ ((-3076135437/6250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (155483479/400000000 : ℚ)) (a := (-944925065503/1000000000000 : ℚ))
      (b := (-3076135437/6250000000 : ℚ)) (t := (4798148504303/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_20 :
    Real.log 2 * nodeT 47 * nodeT 20 ≤
      Real.binEntropy (nodeX 47 * nodeX 20 + nodeF 47 * nodeF 20) := by
  have hp : Real.log ((8183341/20000000 : ℚ) : ℝ) ≤ ((-178726354223/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11816659/20000000 : ℚ) : ℝ) ≤ ((-263110979021/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8183341/20000000 : ℚ)) (a := (-178726354223/200000000000 : ℚ))
      (b := (-263110979021/500000000000 : ℚ)) (t := (4868542822171/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_21 :
    Real.log 2 * nodeT 47 * nodeT 21 ≤
      Real.binEntropy (nodeX 47 * nodeX 21 + nodeF 47 * nodeF 21) := by
  have hp : Real.log ((170283479/400000000 : ℚ) : ℝ) ≤ ((-853999975299/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((229716521/400000000 : ℚ) : ℝ) ≤ ((-554618515747/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (170283479/400000000 : ℚ)) (a := (-853999975299/1000000000000 : ℚ))
      (b := (-554618515747/1000000000000 : ℚ)) (t := (12295994780951/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_22 :
    Real.log 2 * nodeT 47 * nodeT 22 ≤
      Real.binEntropy (nodeX 47 * nodeX 22 + nodeF 47 * nodeF 22) := by
  have hp : Real.log ((429017027/1000000000 : ℚ) : ℝ) ≤ ((-423129335431/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((570982973/1000000000 : ℚ) : ℝ) ≤ ((-280197944691/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (429017027/1000000000 : ℚ)) (a := (-423129335431/500000000000 : ℚ))
      (b := (-280197944691/500000000000 : ℚ)) (t := (12315687066081/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_23 :
    Real.log 2 * nodeT 47 * nodeT 23 ≤
      Real.binEntropy (nodeX 47 * nodeX 23 + nodeF 47 * nodeF 23) := by
  have hp : Real.log ((217816843/500000000 : ℚ) : ℝ) ≤ ((-166190711699/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((282183157/500000000 : ℚ) : ℝ) ≤ ((-286025872701/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (217816843/500000000 : ℚ)) (a := (-166190711699/200000000000 : ℚ))
      (b := (-286025872701/500000000000 : ℚ)) (t := (3087538697229/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_24 :
    Real.log 2 * nodeT 47 * nodeT 24 ≤
      Real.binEntropy (nodeX 47 * nodeX 24 + nodeF 47 * nodeF 24) := by
  have hp : Real.log ((88450069/200000000 : ℚ) : ℝ) ≤ ((-815879165837/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((111549931/200000000 : ℚ) : ℝ) ≤ ((-583845064223/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (88450069/200000000 : ℚ)) (a := (-815879165837/1000000000000 : ℚ))
      (b := (-583845064223/1000000000000 : ℚ)) (t := (24757750803471/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_25 :
    Real.log 2 * nodeT 47 * nodeT 25 ≤
      Real.binEntropy (nodeX 47 * nodeX 25 + nodeF 47 * nodeF 25) := by
  have hp : Real.log ((112216751/250000000 : ℚ) : ℝ) ≤ ((-801028640013/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((137783249/250000000 : ℚ) : ℝ) ≤ ((-5957791269/10000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (112216751/250000000 : ℚ)) (a := (-801028640013/1000000000000 : ℚ))
      (b := (-5957791269/10000000000 : ℚ)) (t := (12401426927001/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_26 :
    Real.log 2 * nodeT 47 * nodeT 26 ≤
      Real.binEntropy (nodeX 47 * nodeX 26 + nodeF 47 * nodeF 26) := by
  have hp : Real.log ((455483663/1000000000 : ℚ) : ℝ) ≤ ((-786395429003/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((544516337/1000000000 : ℚ) : ℝ) ≤ ((-607857333383/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (455483663/1000000000 : ℚ)) (a := (-786395429003/1000000000000 : ℚ))
      (b := (-607857333383/1000000000000 : ℚ)) (t := (12419227159451/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_27 :
    Real.log 2 * nodeT 47 * nodeT 27 ≤
      Real.binEntropy (nodeX 47 * nodeX 27 + nodeF 47 * nodeF 27) := by
  have hp : Real.log ((183516797/400000000 : ℚ) : ℝ) ≤ ((-389579173507/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((216483203/400000000 : ℚ) : ℝ) ≤ ((-613951586967/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (183516797/400000000 : ℚ)) (a := (-389579173507/500000000000 : ℚ))
      (b := (-613951586967/1000000000000 : ℚ)) (t := (24853107769/25000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_28 :
    Real.log 2 * nodeT 47 * nodeT 28 ≤
      Real.binEntropy (nodeX 47 * nodeX 28 + nodeF 47 * nodeF 28) := by
  have hp : Real.log ((231050161/500000000 : ℚ) : ℝ) ≤ ((-192993316071/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((268949839/500000000 : ℚ) : ℝ) ≤ ((-155020802081/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (231050161/500000000 : ℚ)) (a := (-192993316071/250000000000 : ℚ))
      (b := (-155020802081/250000000000 : ℚ)) (t := (12432381904663/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_29 :
    Real.log 2 * nodeT 47 * nodeT 29 ≤
      Real.binEntropy (nodeX 47 * nodeX 29 + nodeF 47 * nodeF 29) := by
  have hp : Real.log ((468716981/1000000000 : ℚ) : ℝ) ≤ ((-189439036177/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((531283019/1000000000 : ℚ) : ℝ) ≤ ((-31623020363/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (468716981/1000000000 : ℚ)) (a := (-189439036177/250000000000 : ℚ))
      (b := (-31623020363/50000000000 : ℚ)) (t := (2488280801699/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_30 :
    Real.log 2 * nodeT 47 * nodeT 30 ≤
      Real.binEntropy (nodeX 47 * nodeX 30 + nodeF 47 * nodeF 30) := by
  have hp : Real.log ((47454599845791/100000000000000 : ℚ) : ℝ) ≤ ((-29815868989/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((52545400154209/100000000000000 : ℚ) : ℝ) ≤ ((-643492625239/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (47454599845791/100000000000000 : ℚ)) (a := (-29815868989/40000000000 : ℚ))
      (b := (-643492625239/1000000000000 : ℚ)) (t := (12445103469393/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_31 :
    Real.log 2 * nodeT 47 * nodeT 31 ≤
      Real.binEntropy (nodeX 47 * nodeX 31 + nodeF 47 * nodeF 31) := by
  have hp : Real.log ((48020243806011/100000000000000 : ℚ) : ℝ) ≤ ((-183386879507/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((51979756193989/100000000000000 : ℚ) : ℝ) ≤ ((-654315847163/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (48020243806011/100000000000000 : ℚ)) (a := (-183386879507/250000000000 : ℚ))
      (b := (-654315847163/1000000000000 : ℚ)) (t := (194480609617/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_32 :
    Real.log 2 * nodeT 47 * nodeT 32 ≤
      Real.binEntropy (nodeX 47 * nodeX 32 + nodeF 47 * nodeF 32) := by
  have hp : Real.log ((12146472137393/25000000000000 : ℚ) : ℝ) ≤ ((-721837056303/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12853527862607/25000000000000 : ℚ) : ℝ) ≤ ((-332628754683/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12146472137393/25000000000000 : ℚ)) (a := (-721837056303/1000000000000 : ℚ))
      (b := (-332628754683/500000000000 : ℚ)) (t := (124474660457/125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_33 :
    Real.log 2 * nodeT 47 * nodeT 33 ≤
      Real.binEntropy (nodeX 47 * nodeX 33 + nodeF 47 * nodeF 33) := by
  have hp : Real.log ((48868711313023/100000000000000 : ℚ) : ℝ) ≤ ((-143206568949/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((51131288686977/100000000000000 : ℚ) : ℝ) ≤ ((-167693393271/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (48868711313023/100000000000000 : ℚ)) (a := (-143206568949/200000000000 : ℚ))
      (b := (-167693393271/250000000000 : ℚ)) (t := (12447612928737/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_34 :
    Real.log 2 * nodeT 47 * nodeT 34 ≤
      Real.binEntropy (nodeX 47 * nodeX 34 + nodeF 47 * nodeF 34) := by
  have hp : Real.log ((49151533293133/100000000000000 : ℚ) : ℝ) ≤ ((-2219569199/3125000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((50848466706867/100000000000000 : ℚ) : ℝ) ≤ ((-338160108601/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49151533293133/100000000000000 : ℚ)) (a := (-2219569199/3125000000 : ℚ))
      (b := (-338160108601/500000000000 : ℚ)) (t := (12447682635941/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_35 :
    Real.log 2 * nodeT 47 * nodeT 35 ≤
      Real.binEntropy (nodeX 47 * nodeX 35 + nodeF 47 * nodeF 35) := by
  have hp : Real.log ((24858589018347/50000000000000 : ℚ) : ℝ) ≤ ((-698819678059/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25141410981653/50000000000000 : ℚ) : ℝ) ≤ ((-687506678871/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24858589018347/50000000000000 : ℚ)) (a := (-698819678059/1000000000000 : ℚ))
      (b := (-687506678871/1000000000000 : ℚ)) (t := (24895427510457/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_36 :
    Real.log 2 * nodeT 47 * nodeT 36 ≤
      Real.binEntropy (nodeX 47 * nodeX 36 + nodeF 47 * nodeF 36) := by
  have hp : Real.log ((25141410998457/50000000000000 : ℚ) : ℝ) ≤ ((-687506678203/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24858589001543/50000000000000 : ℚ) : ℝ) ≤ ((-139763935747/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25141410998457/50000000000000 : ℚ)) (a := (-687506678203/1000000000000 : ℚ))
      (b := (-139763935747/200000000000 : ℚ)) (t := (24895427510457/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_37 :
    Real.log 2 * nodeT 47 * nodeT 37 ≤
      Real.binEntropy (nodeX 47 * nodeX 37 + nodeF 47 * nodeF 37) := by
  have hp : Real.log ((2033938669619/4000000000000 : ℚ) : ℝ) ≤ ((-676320216541/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1966061330381/4000000000000 : ℚ) : ℝ) ≤ ((-177565536091/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2033938669619/4000000000000 : ℚ)) (a := (-676320216541/1000000000000 : ℚ))
      (b := (-177565536091/250000000000 : ℚ)) (t := (12447682635941/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_38 :
    Real.log 2 * nodeT 47 * nodeT 38 ≤
      Real.binEntropy (nodeX 47 * nodeX 38 + nodeF 47 * nodeF 38) := by
  have hp : Real.log ((12853527871009/25000000000000 : ℚ) : ℝ) ≤ ((-83157188589/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12146472128991/25000000000000 : ℚ) : ℝ) ≤ ((-144367411399/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12853527871009/25000000000000 : ℚ)) (a := (-83157188589/125000000000 : ℚ))
      (b := (-144367411399/200000000000 : ℚ)) (t := (124474660457/125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_39 :
    Real.log 2 * nodeT 47 * nodeT 39 ≤
      Real.binEntropy (nodeX 47 * nodeX 39 + nodeF 47 * nodeF 39) := by
  have hp : Real.log ((25848466732073/50000000000000 : ℚ) : ℝ) ≤ ((-659771720269/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24151533267927/50000000000000 : ℚ) : ℝ) ≤ ((-363837568993/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25848466732073/50000000000000 : ℚ)) (a := (-659771720269/1000000000000 : ℚ))
      (b := (-363837568993/500000000000 : ℚ)) (t := (4978879367931/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_40 :
    Real.log 2 * nodeT 47 * nodeT 40 ≤
      Real.binEntropy (nodeX 47 * nodeX 40 + nodeF 47 * nodeF 40) := by
  have hp : Real.log ((51979756227597/100000000000000 : ℚ) : ℝ) ≤ ((-654315846517/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((48020243772403/100000000000000 : ℚ) : ℝ) ≤ ((-91693439841/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51979756227597/100000000000000 : ℚ)) (a := (-654315846517/1000000000000 : ℚ))
      (b := (-91693439841/125000000000 : ℚ)) (t := (194480609617/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_41 :
    Real.log 2 * nodeT 47 * nodeT 41 ≤
      Real.binEntropy (nodeX 47 * nodeX 41 + nodeF 47 * nodeF 41) := by
  have hp : Real.log ((52545400187817/100000000000000 : ℚ) : ℝ) ≤ ((-643492624599/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((47454599812183/100000000000000 : ℚ) : ℝ) ≤ ((-372698362717/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (52545400187817/100000000000000 : ℚ)) (a := (-643492624599/1000000000000 : ℚ))
      (b := (-372698362717/500000000000 : ℚ)) (t := (12445103469393/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_42 :
    Real.log 2 * nodeT 47 * nodeT 42 ≤
      Real.binEntropy (nodeX 47 * nodeX 42 + nodeF 47 * nodeF 42) := by
  have hp : Real.log ((26555522465689/50000000000000 : ℚ) : ℝ) ≤ ((-158196319223/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23444477534311/50000000000000 : ℚ) : ℝ) ≤ ((-75738803787/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26555522465689/50000000000000 : ℚ)) (a := (-158196319223/250000000000 : ℚ))
      (b := (-75738803787/100000000000 : ℚ)) (t := (24883771470131/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_43 :
    Real.log 2 * nodeT 47 * nodeT 43 ≤
      Real.binEntropy (nodeX 47 * nodeX 43 + nodeF 47 * nodeF 43) := by
  have hp : Real.log ((53676689674939/100000000000000 : ℚ) : ℝ) ≤ ((-622191362977/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((46323310325061/100000000000000 : ℚ) : ℝ) ≤ ((-769524888843/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (53676689674939/100000000000000 : ℚ)) (a := (-622191362977/1000000000000 : ℚ))
      (b := (-769524888843/1000000000000 : ℚ)) (t := (12436340278033/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_44 :
    Real.log 2 * nodeT 47 * nodeT 44 ≤
      Real.binEntropy (nodeX 47 * nodeX 44 + nodeF 47 * nodeF 44) := by
  have hp : Real.log ((108484668837/200000000000 : ℚ) : ℝ) ≤ ((-611708504589/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((91515331163/200000000000 : ℚ) : ℝ) ≤ ((-156362170921/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (108484668837/200000000000 : ℚ)) (a := (-611708504589/1000000000000 : ℚ))
      (b := (-156362170921/200000000000 : ℚ)) (t := (24855076997513/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_45 :
    Real.log 2 * nodeT 47 * nodeT 45 ≤
      Real.binEntropy (nodeX 47 * nodeX 45 + nodeF 47 * nodeF 45) := by
  have hp : Real.log ((5452515639861/10000000000000 : ℚ) : ℝ) ≤ ((-303254002759/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((4547484360139/10000000000000 : ℚ) : ℝ) ≤ ((-98501362601/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (5452515639861/10000000000000 : ℚ)) (a := (-303254002759/500000000000 : ℚ))
      (b := (-98501362601/125000000000 : ℚ)) (t := (194087261823/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_46 :
    Real.log 2 * nodeT 47 * nodeT 46 ≤
      Real.binEntropy (nodeX 47 * nodeX 46 + nodeF 47 * nodeF 46) := by
  have hp : Real.log ((342549864867/625000000000 : ℚ) : ℝ) ≤ ((-24053376471/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((282450135133/625000000000 : ℚ) : ℝ) ≤ ((-79424962753/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (342549864867/625000000000 : ℚ)) (a := (-24053376471/40000000000 : ℚ))
      (b := (-79424962753/100000000000 : ℚ)) (t := (1551799369561/1562500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_47_47 :
    Real.log 2 * nodeT 47 * nodeT 47 ≤
      Real.binEntropy (nodeX 47 * nodeX 47 + nodeF 47 * nodeF 47) := by
  have hp : Real.log ((55373623122281/100000000000000 : ℚ) : ℝ) ≤ ((-591066822537/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((44626376877719/100000000000000 : ℚ) : ℝ) ≤ ((-403422545979/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (55373623122281/100000000000000 : ℚ)) (a := (-591066822537/1000000000000 : ℚ))
      (b := (-403422545979/500000000000 : ℚ)) (t := (6197824348849/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_47 (j : ℕ) (hj : j ≤ 47) :
    Real.log 2 * nodeT 47 * nodeT j ≤
      Real.binEntropy (nodeX 47 * nodeX j + nodeF 47 * nodeF j) := by
  interval_cases j
  · exact pair_47_00
  · exact pair_47_01
  · exact pair_47_02
  · exact pair_47_03
  · exact pair_47_04
  · exact pair_47_05
  · exact pair_47_06
  · exact pair_47_07
  · exact pair_47_08
  · exact pair_47_09
  · exact pair_47_10
  · exact pair_47_11
  · exact pair_47_12
  · exact pair_47_13
  · exact pair_47_14
  · exact pair_47_15
  · exact pair_47_16
  · exact pair_47_17
  · exact pair_47_18
  · exact pair_47_19
  · exact pair_47_20
  · exact pair_47_21
  · exact pair_47_22
  · exact pair_47_23
  · exact pair_47_24
  · exact pair_47_25
  · exact pair_47_26
  · exact pair_47_27
  · exact pair_47_28
  · exact pair_47_29
  · exact pair_47_30
  · exact pair_47_31
  · exact pair_47_32
  · exact pair_47_33
  · exact pair_47_34
  · exact pair_47_35
  · exact pair_47_36
  · exact pair_47_37
  · exact pair_47_38
  · exact pair_47_39
  · exact pair_47_40
  · exact pair_47_41
  · exact pair_47_42
  · exact pair_47_43
  · exact pair_47_44
  · exact pair_47_45
  · exact pair_47_46
  · exact pair_47_47

end Frankl.Certificate
