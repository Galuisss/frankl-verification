import Frankl.CertificateNodes.Row51

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_53_00 :
    Real.log 2 * nodeT 53 * nodeT 0 ≤
      Real.binEntropy (nodeX 53 * nodeX 0 + nodeF 53 * nodeF 0) := by
  have h : 0 ≤ nodeX 53 * nodeX 0 + nodeF 53 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 53 * nodeX 0 + nodeF 53 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_53_01 :
    Real.log 2 * nodeT 53 * nodeT 1 ≤
      Real.binEntropy (nodeX 53 * nodeX 1 + nodeF 53 * nodeF 1) := by
  have hp : Real.log ((7/320 : ℚ) : ℝ) ≤ ((-764482169347/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((313/320 : ℚ) : ℝ) ≤ ((-88471221/4000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/320 : ℚ)) (a := (-764482169347/200000000000 : ℚ))
      (b := (-88471221/4000000000 : ℚ)) (t := (260834612507/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_02 :
    Real.log 2 * nodeT 53 * nodeT 2 ≤
      Real.binEntropy (nodeX 53 * nodeX 2 + nodeF 53 * nodeF 2) := by
  have hp : Real.log ((7/160 : ℚ) : ℝ) ≤ ((-125170546647/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((153/160 : ℚ) : ℝ) ≤ ((-22367946919/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/160 : ℚ)) (a := (-125170546647/40000000000 : ℚ))
      (b := (-22367946919/500000000000 : ℚ)) (t := (147563133767/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_03 :
    Real.log 2 * nodeT 53 * nodeT 3 ≤
      Real.binEntropy (nodeX 53 * nodeX 3 + nodeF 53 * nodeF 3) := by
  have hp : Real.log ((21/320 : ℚ) : ℝ) ≤ ((-2723798558067/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((299/320 : ℚ) : ℝ) ≤ ((-42423389/625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/320 : ℚ)) (a := (-2723798558067/1000000000000 : ℚ))
      (b := (-42423389/625000000 : ℚ)) (t := (2643701362057/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_04 :
    Real.log 2 * nodeT 53 * nodeT 4 ≤
      Real.binEntropy (nodeX 53 * nodeX 4 + nodeF 53 * nodeF 4) := by
  have hp : Real.log ((7/80 : ℚ) : ℝ) ≤ ((-487223297123/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((73/80 : ℚ) : ℝ) ≤ ((-45783596761/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/80 : ℚ)) (a := (-487223297123/200000000000 : ℚ))
      (b := (-45783596761/500000000000 : ℚ)) (t := (16666586345507/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_05 :
    Real.log 2 * nodeT 53 * nodeT 5 ≤
      Real.binEntropy (nodeX 53 * nodeX 5 + nodeF 53 * nodeF 5) := by
  have hp : Real.log ((7/64 : ℚ) : ℝ) ≤ ((-2212972934301/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((57/64 : ℚ) : ℝ) ≤ ((-57915907761/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/64 : ℚ)) (a := (-2212972934301/1000000000000 : ℚ))
      (b := (-57915907761/500000000000 : ℚ)) (t := (2481186038569/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_06 :
    Real.log 2 * nodeT 53 * nodeT 6 ≤
      Real.binEntropy (nodeX 53 * nodeX 6 + nodeF 53 * nodeF 6) := by
  have hp : Real.log ((21/160 : ℚ) : ℝ) ≤ ((-2030651377507/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((139/160 : ℚ) : ℝ) ≤ ((-1406998821/10000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/160 : ℚ)) (a := (-2030651377507/1000000000000 : ℚ))
      (b := (-1406998821/10000000000 : ℚ)) (t := (11401447937089/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_07 :
    Real.log 2 * nodeT 53 * nodeT 7 ≤
      Real.binEntropy (nodeX 53 * nodeX 7 + nodeF 53 * nodeF 7) := by
  have hp : Real.log ((49/320 : ℚ) : ℝ) ≤ ((-23456258721/12500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((271/320 : ℚ) : ℝ) ≤ ((-166202174911/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49/320 : ℚ)) (a := (-23456258721/12500000000 : ℚ))
      (b := (-166202174911/1000000000000 : ℚ)) (t := (25549463338133/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_08 :
    Real.log 2 * nodeT 53 * nodeT 8 ≤
      Real.binEntropy (nodeX 53 * nodeX 8 + nodeF 53 * nodeF 8) := by
  have hp : Real.log ((7/40 : ℚ) : ℝ) ≤ ((-348593861011/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((33/40 : ℚ) : ℝ) ≤ ((-48092973161/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/40 : ℚ)) (a := (-348593861011/200000000000 : ℚ))
      (b := (-48092973161/250000000000 : ℚ)) (t := (27998148084641/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_09 :
    Real.log 2 * nodeT 53 * nodeT 9 ≤
      Real.binEntropy (nodeX 53 * nodeX 9 + nodeF 53 * nodeF 9) := by
  have hp : Real.log ((63/320 : ℚ) : ℝ) ≤ ((-1625186269399/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((257/320 : ℚ) : ℝ) ≤ ((-43848982179/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (63/320 : ℚ)) (a := (-1625186269399/1000000000000 : ℚ))
      (b := (-43848982179/200000000000 : ℚ)) (t := (60081576519923/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_10 :
    Real.log 2 * nodeT 53 * nodeT 10 ≤
      Real.binEntropy (nodeX 53 * nodeX 10 + nodeF 53 * nodeF 10) := by
  have hp : Real.log ((7/32 : ℚ) : ℝ) ≤ ((-1519825753741/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25/32 : ℚ) : ℝ) ≤ ((-30857509741/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/32 : ℚ)) (a := (-1519825753741/1000000000000 : ℚ))
      (b := (-30857509741/125000000000 : ℚ)) (t := (31913813702211/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_11 :
    Real.log 2 * nodeT 53 * nodeT 11 ≤
      Real.binEntropy (nodeX 53 * nodeX 11 + nodeF 53 * nodeF 11) := by
  have hp : Real.log ((77/320 : ℚ) : ℝ) ≤ ((-1424515573937/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((243/320 : ℚ) : ℝ) ≤ ((-5505191049/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (77/320 : ℚ)) (a := (-1424515573937/1000000000000 : ℚ))
      (b := (-5505191049/20000000000 : ℚ)) (t := (67261127003609/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_12 :
    Real.log 2 * nodeT 53 * nodeT 12 ≤
      Real.binEntropy (nodeX 53 * nodeX 12 + nodeF 53 * nodeF 12) := by
  have hp : Real.log ((21/80 : ℚ) : ℝ) ≤ ((-1337504196947/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((59/80 : ℚ) : ℝ) ≤ ((-60897838153/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/80 : ℚ)) (a := (-1337504196947/1000000000000 : ℚ))
      (b := (-60897838153/200000000000 : ℚ)) (t := (70403568536259/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_13 :
    Real.log 2 * nodeT 53 * nodeT 13 ≤
      Real.binEntropy (nodeX 53 * nodeX 13 + nodeF 53 * nodeF 13) := by
  have hp : Real.log ((91/320 : ℚ) : ℝ) ≤ ((-1257461489273/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((229/320 : ℚ) : ℝ) ≤ ((-83649748059/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (91/320 : ℚ)) (a := (-1257461489273/1000000000000 : ℚ))
      (b := (-83649748059/250000000000 : ℚ)) (t := (36636259415539/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_14 :
    Real.log 2 * nodeT 53 * nodeT 14 ≤
      Real.binEntropy (nodeX 53 * nodeX 14 + nodeF 53 * nodeF 14) := by
  have hp : Real.log ((49/160 : ℚ) : ℝ) ≤ ((-3697979741/3125000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((111/160 : ℚ) : ℝ) ≤ ((-182821806959/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49/160 : ℚ)) (a := (-3697979741/3125000000 : ℚ))
      (b := (-182821806959/500000000000 : ℚ)) (t := (37941256754093/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_15 :
    Real.log 2 * nodeT 53 * nodeT 15 ≤
      Real.binEntropy (nodeX 53 * nodeX 15 + nodeF 53 * nodeF 15) := by
  have hp : Real.log ((21/64 : ℚ) : ℝ) ≤ ((-1114360645633/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((43/64 : ℚ) : ℝ) ≤ ((-397682967663/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/64 : ℚ)) (a := (-1114360645633/1000000000000 : ℚ))
      (b := (-397682967663/1000000000000 : ℚ)) (t := (78245677401927/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_16 :
    Real.log 2 * nodeT 53 * nodeT 16 ≤
      Real.binEntropy (nodeX 53 * nodeX 16 + nodeF 53 * nodeF 16) := by
  have hp : Real.log ((7/20 : ℚ) : ℝ) ≤ ((-209964424899/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((13/20 : ℚ) : ℝ) ≤ ((-430782916089/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/20 : ℚ)) (a := (-209964424899/200000000000 : ℚ))
      (b := (-430782916089/1000000000000 : ℚ)) (t := (16074437089277/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_17 :
    Real.log 2 * nodeT 53 * nodeT 17 ≤
      Real.binEntropy (nodeX 53 * nodeX 17 + nodeF 53 * nodeF 17) := by
  have hp : Real.log ((119/320 : ℚ) : ℝ) ≤ ((-989197502679/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((201/320 : ℚ) : ℝ) ≤ ((-465016087731/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (119/320 : ℚ)) (a := (-989197502679/1000000000000 : ℚ))
      (b := (-465016087731/1000000000000 : ℚ)) (t := (82270626065887/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_18 :
    Real.log 2 * nodeT 53 * nodeT 18 ≤
      Real.binEntropy (nodeX 53 * nodeX 18 + nodeF 53 * nodeF 18) := by
  have hp : Real.log ((63/160 : ℚ) : ℝ) ≤ ((-932039088839/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((97/160 : ℚ) : ℝ) ≤ ((-500462836727/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (63/160 : ℚ)) (a := (-932039088839/1000000000000 : ℚ))
      (b := (-500462836727/1000000000000 : ℚ)) (t := (20987051257053/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_19 :
    Real.log 2 * nodeT 53 * nodeT 19 ≤
      Real.binEntropy (nodeX 53 * nodeX 19 + nodeF 53 * nodeF 19) := by
  have hp : Real.log ((133/320 : ℚ) : ℝ) ≤ ((-877971867569/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((187/320 : ℚ) : ℝ) ≤ ((-67151547367/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (133/320 : ℚ)) (a := (-877971867569/1000000000000 : ℚ))
      (b := (-67151547367/125000000000 : ℚ)) (t := (17082198722743/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_20 :
    Real.log 2 * nodeT 53 * nodeT 20 ≤
      Real.binEntropy (nodeX 53 * nodeX 20 + nodeF 53 * nodeF 20) := by
  have hp : Real.log ((7/16 : ℚ) : ℝ) ≤ ((-826678573181/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((9/16 : ℚ) : ℝ) ≤ ((-5753641449/10000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/16 : ℚ)) (a := (-826678573181/1000000000000 : ℚ))
      (b := (-5753641449/10000000000 : ℚ)) (t := (17332814085251/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_21 :
    Real.log 2 * nodeT 53 * nodeT 21 ≤
      Real.binEntropy (nodeX 53 * nodeX 21 + nodeF 53 * nodeF 21) := by
  have hp : Real.log ((147/320 : ℚ) : ℝ) ≤ ((-194472102253/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((173/320 : ℚ) : ℝ) ≤ ((-153757350323/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (147/320 : ℚ)) (a := (-194472102253/250000000000 : ℚ))
      (b := (-153757350323/250000000000 : ℚ)) (t := (43775766038431/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_22 :
    Real.log 2 * nodeT 53 * nodeT 22 ≤
      Real.binEntropy (nodeX 53 * nodeX 22 + nodeF 53 * nodeF 22) := by
  have hp : Real.log ((371/800 : ℚ) : ℝ) ≤ ((-768409665057/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((429/800 : ℚ) : ℝ) ≤ ((-19473587773/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (371/800 : ℚ)) (a := (-768409665057/1000000000000 : ℚ))
      (b := (-19473587773/31250000000 : ℚ)) (t := (43845873815961/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_23 :
    Real.log 2 * nodeT 53 * nodeT 23 ≤
      Real.binEntropy (nodeX 53 * nodeX 23 + nodeF 53 * nodeF 23) := by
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
      (b := (-159901603407/250000000000 : ℚ)) (t := (10992146146149/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_24 :
    Real.log 2 * nodeT 53 * nodeT 24 ≤
      Real.binEntropy (nodeX 53 * nodeX 24 + nodeF 53 * nodeF 24) := by
  have hp : Real.log ((77/160 : ℚ) : ℝ) ≤ ((-731368393377/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((83/160 : ℚ) : ℝ) ≤ ((-328166603717/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (77/160 : ℚ)) (a := (-731368393377/1000000000000 : ℚ))
      (b := (-328166603717/500000000000 : ℚ)) (t := (88141669390551/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_25 :
    Real.log 2 * nodeT 53 * nodeT 25 ≤
      Real.binEntropy (nodeX 53 * nodeX 25 + nodeF 53 * nodeF 25) := by
  have hp : Real.log ((49/100 : ℚ) : ℝ) ≤ ((-356674943937/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((51/100 : ℚ) : ℝ) ≤ ((-33667227663/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49/100 : ℚ)) (a := (-356674943937/500000000000 : ℚ))
      (b := (-33667227663/50000000000 : ℚ)) (t := (44151121838481/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_26 :
    Real.log 2 * nodeT 53 * nodeT 26 ≤
      Real.binEntropy (nodeX 53 * nodeX 26 + nodeF 53 * nodeF 26) := by
  have hp : Real.log ((399/800 : ℚ) : ℝ) ≤ ((-27826012431/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((401/800 : ℚ) : ℝ) ≤ ((-345325150179/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (399/800 : ℚ)) (a := (-27826012431/40000000000 : ℚ))
      (b := (-345325150179/500000000000 : ℚ)) (t := (44214493596931/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_27 :
    Real.log 2 * nodeT 53 * nodeT 27 ≤
      Real.binEntropy (nodeX 53 * nodeX 27 + nodeF 53 * nodeF 27) := by
  have hp : Real.log ((161/320 : ℚ) : ℝ) ≤ ((-343458315403/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((159/320 : ℚ) : ℝ) ≤ ((-69941679357/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (161/320 : ℚ)) (a := (-343458315403/500000000000 : ℚ))
      (b := (-69941679357/100000000000 : ℚ)) (t := (88481155889/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_28 :
    Real.log 2 * nodeT 53 * nodeT 28 ≤
      Real.binEntropy (nodeX 53 * nodeX 28 + nodeF 53 * nodeF 28) := by
  have hp : Real.log ((203/400 : ℚ) : ℝ) ≤ ((-678258568063/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((197/400 : ℚ) : ℝ) ≤ ((-354130409183/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (203/400 : ℚ)) (a := (-678258568063/1000000000000 : ℚ))
      (b := (-354130409183/500000000000 : ℚ)) (t := (44261326655903/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_29 :
    Real.log 2 * nodeT 53 * nodeT 29 ≤
      Real.binEntropy (nodeX 53 * nodeX 29 + nodeF 53 * nodeF 29) := by
  have hp : Real.log ((413/800 : ℚ) : ℝ) ≤ ((-661164134703/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((387/800 : ℚ) : ℝ) ≤ ((-145237406927/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (413/800 : ℚ)) (a := (-661164134703/1000000000000 : ℚ))
      (b := (-145237406927/200000000000 : ℚ)) (t := (8858689366219/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_30 :
    Real.log 2 * nodeT 53 * nodeT 30 ≤
      Real.binEntropy (nodeX 53 * nodeX 30 + nodeF 53 * nodeF 30) := by
  have hp : Real.log ((21/40 : ℚ) : ℝ) ≤ ((-644357016387/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((19/40 : ℚ) : ℝ) ≤ ((-11631882421/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/40 : ℚ)) (a := (-644357016387/1000000000000 : ℚ))
      (b := (-11631882421/15625000000 : ℚ)) (t := (44306617521033/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_31 :
    Real.log 2 * nodeT 53 * nodeT 31 ≤
      Real.binEntropy (nodeX 53 * nodeX 31 + nodeF 53 * nodeF 31) := by
  have hp : Real.log ((427/800 : ℚ) : ℝ) ≤ ((-156956928609/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((373/800 : ℚ) : ℝ) ≤ ((-763033308021/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (427/800 : ℚ)) (a := (-156956928609/250000000000 : ℚ))
      (b := (-763033308021/1000000000000 : ℚ)) (t := (692382992777/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_32 :
    Real.log 2 * nodeT 53 * nodeT 32 ≤
      Real.binEntropy (nodeX 53 * nodeX 32 + nodeF 53 * nodeF 32) := by
  have hp : Real.log ((217/400 : ℚ) : ℝ) ≤ ((-152891798391/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((183/400 : ℚ) : ℝ) ≤ ((-781978394263/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (217/400 : ℚ)) (a := (-152891798391/250000000000 : ℚ))
      (b := (-781978394263/1000000000000 : ℚ)) (t := (443150286817/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_33 :
    Real.log 2 * nodeT 53 * nodeT 33 ≤
      Real.binEntropy (nodeX 53 * nodeX 33 + nodeF 53 * nodeF 33) := by
  have hp : Real.log ((35/64 : ℚ) : ℝ) ≤ ((-603535021867/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((29/64 : ℚ) : ℝ) ≤ ((-79158725337/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (35/64 : ℚ)) (a := (-603535021867/1000000000000 : ℚ))
      (b := (-79158725337/100000000000 : ℚ)) (t := (44315551609497/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_34 :
    Real.log 2 * nodeT 53 * nodeT 34 ≤
      Real.binEntropy (nodeX 53 * nodeX 34 + nodeF 53 * nodeF 34) := by
  have hp : Real.log ((441/800 : ℚ) : ℝ) ≤ ((-297783426109/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((359/800 : ℚ) : ℝ) ≤ ((-100161167397/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (441/800 : ℚ)) (a := (-297783426109/500000000000 : ℚ))
      (b := (-100161167397/125000000000 : ℚ)) (t := (44315799778621/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_35 :
    Real.log 2 * nodeT 53 * nodeT 35 ≤
      Real.binEntropy (nodeX 53 * nodeX 35 + nodeF 53 * nodeF 35) := by
  have hp : Real.log ((14/25 : ℚ) : ℝ) ≤ ((-579818495249/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11/25 : ℚ) : ℝ) ≤ ((-410490276033/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (14/25 : ℚ)) (a := (-579818495249/1000000000000 : ℚ))
      (b := (-410490276033/500000000000 : ℚ)) (t := (88631821136817/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_36 :
    Real.log 2 * nodeT 53 * nodeT 36 ≤
      Real.binEntropy (nodeX 53 * nodeX 36 + nodeF 53 * nodeF 36) := by
  have hp : Real.log ((91/160 : ℚ) : ℝ) ≤ ((-564314308713/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((69/160 : ℚ) : ℝ) ≤ ((-841067310633/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (91/160 : ℚ)) (a := (-564314308713/1000000000000 : ℚ))
      (b := (-841067310633/1000000000000 : ℚ)) (t := (88631821136817/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_37 :
    Real.log 2 * nodeT 53 * nodeT 37 ≤
      Real.binEntropy (nodeX 53 * nodeX 37 + nodeF 53 * nodeF 37) := by
  have hp : Real.log ((231/400 : ℚ) : ℝ) ≤ ((-549046836583/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((169/400 : ℚ) : ℝ) ≤ ((-861565832181/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (231/400 : ℚ)) (a := (-549046836583/1000000000000 : ℚ))
      (b := (-861565832181/1000000000000 : ℚ)) (t := (44315799778621/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_38 :
    Real.log 2 * nodeT 53 * nodeT 38 ≤
      Real.binEntropy (nodeX 53 * nodeX 38 + nodeF 53 * nodeF 38) := by
  have hp : Real.log ((469/800 : ℚ) : ℝ) ≤ ((-267004479609/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((331/800 : ℚ) : ℝ) ≤ ((-882493352287/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (469/800 : ℚ)) (a := (-267004479609/500000000000 : ℚ))
      (b := (-882493352287/1000000000000 : ℚ)) (t := (443150286817/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_39 :
    Real.log 2 * nodeT 53 * nodeT 39 ≤
      Real.binEntropy (nodeX 53 * nodeX 39 + nodeF 53 * nodeF 39) := by
  have hp : Real.log ((189/320 : ℚ) : ℝ) ≤ ((-526573980731/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((131/320 : ℚ) : ℝ) ≤ ((-893123672589/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (189/320 : ℚ)) (a := (-526573980731/1000000000000 : ℚ))
      (b := (-893123672589/1000000000000 : ℚ)) (t := (17725630355811/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_40 :
    Real.log 2 * nodeT 53 * nodeT 40 ≤
      Real.binEntropy (nodeX 53 * nodeX 40 + nodeF 53 * nodeF 40) := by
  have hp : Real.log ((119/200 : ℚ) : ℝ) ≤ ((-519193873433/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((81/200 : ℚ) : ℝ) ≤ ((-28245881621/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (119/200 : ℚ)) (a := (-519193873433/1000000000000 : ℚ))
      (b := (-28245881621/31250000000 : ℚ)) (t := (692382992777/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_41 :
    Real.log 2 * nodeT 53 * nodeT 41 ≤
      Real.binEntropy (nodeX 53 * nodeX 41 + nodeF 53 * nodeF 41) := by
  have hp : Real.log ((483/800 : ℚ) : ℝ) ≤ ((-126148768503/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((317/800 : ℚ) : ℝ) ≤ ((-925709953787/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (483/800 : ℚ)) (a := (-126148768503/250000000000 : ℚ))
      (b := (-925709953787/1000000000000 : ℚ)) (t := (44306617521033/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_42 :
    Real.log 2 * nodeT 53 * nodeT 42 ≤
      Real.binEntropy (nodeX 53 * nodeX 42 + nodeF 53 * nodeF 42) := by
  have hp : Real.log ((49/80 : ℚ) : ℝ) ≤ ((-6127579207/12500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((31/80 : ℚ) : ℝ) ≤ ((-189607886037/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49/80 : ℚ)) (a := (-6127579207/12500000000 : ℚ))
      (b := (-189607886037/200000000000 : ℚ)) (t := (88590323714011/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_43 :
    Real.log 2 * nodeT 53 * nodeT 43 ≤
      Real.binEntropy (nodeX 53 * nodeX 43 + nodeF 53 * nodeF 43) := by
  have hp : Real.log ((497/800 : ℚ) : ℝ) ≤ ((-7437839087/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((303/800 : ℚ) : ℝ) ≤ ((-194175784431/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (497/800 : ℚ)) (a := (-7437839087/15625000000 : ℚ))
      (b := (-194175784431/200000000000 : ℚ)) (t := (44275419116873/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_44 :
    Real.log 2 * nodeT 53 * nodeT 44 ≤
      Real.binEntropy (nodeX 53 * nodeX 44 + nodeF 53 * nodeF 44) := by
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
      (b := (-49712613667/50000000000 : ℚ)) (t := (88488166666753/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_45 :
    Real.log 2 * nodeT 53 * nodeT 45 ≤
      Real.binEntropy (nodeX 53 * nodeX 45 + nodeF 53 * nodeF 45) := by
  have hp : Real.log ((203/320 : ℚ) : ℝ) ≤ ((-113778754187/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((117/320 : ℚ) : ℝ) ≤ ((-1006147060993/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (203/320 : ℚ)) (a := (-113778754187/250000000000 : ℚ))
      (b := (-1006147060993/1000000000000 : ℚ)) (t := (690982609863/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_46 :
    Real.log 2 * nodeT 53 * nodeT 46 ≤
      Real.binEntropy (nodeX 53 * nodeX 46 + nodeF 53 * nodeF 46) := by
  have hp : Real.log ((511/800 : ℚ) : ℝ) ≤ ((-448242137461/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((289/800 : ℚ) : ℝ) ≤ ((-15909141243/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (511/800 : ℚ)) (a := (-448242137461/1000000000000 : ℚ))
      (b := (-15909141243/15625000000 : ℚ)) (t := (5524661269841/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_47 :
    Real.log 2 * nodeT 53 * nodeT 47 ≤
      Real.binEntropy (nodeX 53 * nodeX 47 + nodeF 53 * nodeF 47) := by
  have hp : Real.log ((259/400 : ℚ) : ℝ) ≤ ((-86927297081/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((141/400 : ℚ) : ℝ) ≤ ((-521352328363/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (259/400 : ℚ)) (a := (-86927297081/200000000000 : ℚ))
      (b := (-521352328363/500000000000 : ℚ)) (t := (22065275195369/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_48 :
    Real.log 2 * nodeT 53 * nodeT 48 ≤
      Real.binEntropy (nodeX 53 * nodeX 48 + nodeF 53 * nodeF 48) := by
  have hp : Real.log ((21/32 : ℚ) : ℝ) ≤ ((-421213465073/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11/32 : ℚ) : ℝ) ≤ ((-533920314999/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/32 : ℚ)) (a := (-421213465073/1000000000000 : ℚ))
      (b := (-533920314999/500000000000 : ℚ)) (t := (17615496443853/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_49 :
    Real.log 2 * nodeT 53 * nodeT 49 ≤
      Real.binEntropy (nodeX 53 * nodeX 49 + nodeF 53 * nodeF 49) := by
  have hp : Real.log ((217/320 : ℚ) : ℝ) ≤ ((-1553694569/4000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((103/320 : ℚ) : ℝ) ≤ ((-1133592007561/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (217/320 : ℚ)) (a := (-1553694569/4000000000 : ℚ))
      (b := (-1133592007561/1000000000000 : ℚ)) (t := (4365924177153/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_50 :
    Real.log 2 * nodeT 53 * nodeT 50 ≤
      Real.binEntropy (nodeX 53 * nodeX 50 + nodeF 53 * nodeF 50) := by
  have hp : Real.log ((7/10 : ℚ) : ℝ) ≤ ((-71334988787/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((3/10 : ℚ) : ℝ) ≤ ((-601986402161/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/10 : ℚ)) (a := (-71334988787/200000000000 : ℚ))
      (b := (-601986402161/500000000000 : ℚ)) (t := (86054301162221/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_51 :
    Real.log 2 * nodeT 53 * nodeT 51 ≤
      Real.binEntropy (nodeX 53 * nodeX 51 + nodeF 53 * nodeF 51) := by
  have hp : Real.log ((231/320 : ℚ) : ℝ) ≤ ((-81475821317/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((89/320 : ℚ) : ℝ) ≤ ((-639842313029/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (231/320 : ℚ)) (a := (-81475821317/250000000000 : ℚ))
      (b := (-639842313029/500000000000 : ℚ)) (t := (21064054590957/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_52 :
    Real.log 2 * nodeT 53 * nodeT 52 ≤
      Real.binEntropy (nodeX 53 * nodeX 52 + nodeF 53 * nodeF 52) := by
  have hp : Real.log ((119/160 : ℚ) : ℝ) ≤ ((-296050322119/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((41/160 : ℚ) : ℝ) ≤ ((-680800874263/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (119/160 : ℚ)) (a := (-296050322119/1000000000000 : ℚ))
      (b := (-680800874263/500000000000 : ℚ)) (t := (81811637271049/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_53_53 :
    Real.log 2 * nodeT 53 * nodeT 53 ≤
      Real.binEntropy (nodeX 53 * nodeX 53 + nodeF 53 * nodeF 53) := by
  have hp : Real.log ((49/64 : ℚ) : ℝ) ≤ ((-133531392623/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((15/64 : ℚ) : ℝ) ≤ ((-725416441127/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49/64 : ℚ)) (a := (-133531392623/500000000000 : ℚ))
      (b := (-725416441127/500000000000 : ℚ)) (t := (78556012891489/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_53 (j : ℕ) (hj : j ≤ 53) :
    Real.log 2 * nodeT 53 * nodeT j ≤
      Real.binEntropy (nodeX 53 * nodeX j + nodeF 53 * nodeF j) := by
  interval_cases j
  · exact pair_53_00
  · exact pair_53_01
  · exact pair_53_02
  · exact pair_53_03
  · exact pair_53_04
  · exact pair_53_05
  · exact pair_53_06
  · exact pair_53_07
  · exact pair_53_08
  · exact pair_53_09
  · exact pair_53_10
  · exact pair_53_11
  · exact pair_53_12
  · exact pair_53_13
  · exact pair_53_14
  · exact pair_53_15
  · exact pair_53_16
  · exact pair_53_17
  · exact pair_53_18
  · exact pair_53_19
  · exact pair_53_20
  · exact pair_53_21
  · exact pair_53_22
  · exact pair_53_23
  · exact pair_53_24
  · exact pair_53_25
  · exact pair_53_26
  · exact pair_53_27
  · exact pair_53_28
  · exact pair_53_29
  · exact pair_53_30
  · exact pair_53_31
  · exact pair_53_32
  · exact pair_53_33
  · exact pair_53_34
  · exact pair_53_35
  · exact pair_53_36
  · exact pair_53_37
  · exact pair_53_38
  · exact pair_53_39
  · exact pair_53_40
  · exact pair_53_41
  · exact pair_53_42
  · exact pair_53_43
  · exact pair_53_44
  · exact pair_53_45
  · exact pair_53_46
  · exact pair_53_47
  · exact pair_53_48
  · exact pair_53_49
  · exact pair_53_50
  · exact pair_53_51
  · exact pair_53_52
  · exact pair_53_53

end Frankl.Certificate
