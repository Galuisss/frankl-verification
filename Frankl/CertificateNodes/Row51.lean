import Frankl.CertificateNodes.Row49

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_51_00 :
    Real.log 2 * nodeT 51 * nodeT 0 ≤
      Real.binEntropy (nodeX 51 * nodeX 0 + nodeF 51 * nodeF 0) := by
  have h : 0 ≤ nodeX 51 * nodeX 0 + nodeF 51 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 51 * nodeX 0 + nodeF 51 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_51_01 :
    Real.log 2 * nodeT 51 * nodeT 1 ≤
      Real.binEntropy (nodeX 51 * nodeX 1 + nodeF 51 * nodeF 1) := by
  have hp : Real.log ((33/1600 : ℚ) : ℝ) ≤ ((-1940625673379/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1567/1600 : ℚ) : ℝ) ≤ ((-5210166467/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33/1600 : ℚ)) (a := (-1940625673379/500000000000 : ℚ))
      (b := (-5210166467/250000000000 : ℚ)) (t := (69940343391/625000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_02 :
    Real.log 2 * nodeT 51 * nodeT 2 ≤
      Real.binEntropy (nodeX 51 * nodeX 2 + nodeF 51 * nodeF 2) := by
  have hp : Real.log ((33/800 : ℚ) : ℝ) ≤ ((-1594052083099/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((767/800 : ℚ) : ℝ) ≤ ((-42124926297/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33/800 : ℚ)) (a := (-1594052083099/500000000000 : ℚ))
      (b := (-42124926297/1000000000000 : ℚ)) (t := (39567663771/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_03 :
    Real.log 2 * nodeT 51 * nodeT 3 ≤
      Real.binEntropy (nodeX 51 * nodeX 3 + nodeF 51 * nodeF 3) := by
  have hp : Real.log ((99/1600 : ℚ) : ℝ) ≤ ((-278263905809/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1501/1600 : ℚ) : ℝ) ≤ ((-63872076591/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (99/1600 : ℚ)) (a := (-278263905809/100000000000 : ℚ))
      (b := (-63872076591/1000000000000 : ℚ)) (t := (708883607541/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_04 :
    Real.log 2 * nodeT 51 * nodeT 4 ≤
      Real.binEntropy (nodeX 51 * nodeX 4 + nodeF 51 * nodeF 4) := by
  have hp : Real.log ((33/400 : ℚ) : ℝ) ≤ ((-1247478492819/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((367/400 : ℚ) : ℝ) ≤ ((-1722053981/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33/400 : ℚ)) (a := (-1247478492819/500000000000 : ℚ))
      (b := (-1722053981/20000000000 : ℚ)) (t := (4468988072391/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_05 :
    Real.log 2 * nodeT 51 * nodeT 5 ≤
      Real.binEntropy (nodeX 51 * nodeX 5 + nodeF 51 * nodeF 5) := by
  have hp : Real.log ((33/320 : ℚ) : ℝ) ≤ ((-567953358581/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((287/320 : ℚ) : ℝ) ≤ ((-108838780031/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33/320 : ℚ)) (a := (-567953358581/250000000000 : ℚ))
      (b := (-108838780031/1000000000000 : ℚ)) (t := (665306654997/1562500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_06 :
    Real.log 2 * nodeT 51 * nodeT 6 ≤
      Real.binEntropy (nodeX 51 * nodeX 6 + nodeF 51 * nodeF 6) := by
  have hp : Real.log ((99/800 : ℚ) : ℝ) ≤ ((-208949187753/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((701/800 : ℚ) : ℝ) ≤ ((-13210384063/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (99/800 : ℚ)) (a := (-208949187753/100000000000 : ℚ))
      (b := (-13210384063/100000000000 : ℚ)) (t := (3057190823757/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_07 :
    Real.log 2 * nodeT 51 * nodeT 7 ≤
      Real.binEntropy (nodeX 51 * nodeX 7 + nodeF 51 * nodeF 7) := by
  have hp : Real.log ((231/1600 : ℚ) : ℝ) ≤ ((-1935341197703/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1369/1600 : ℚ) : ℝ) ≤ ((-19490385367/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (231/1600 : ℚ)) (a := (-1935341197703/1000000000000 : ℚ))
      (b := (-19490385367/125000000000 : ℚ)) (t := (6850847830929/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_08 :
    Real.log 2 * nodeT 51 * nodeT 8 ≤
      Real.binEntropy (nodeX 51 * nodeX 8 + nodeF 51 * nodeF 8) := by
  have hp : Real.log ((33/200 : ℚ) : ℝ) ≤ ((-900904902539/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((167/200 : ℚ) : ℝ) ≤ ((-11270222133/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33/200 : ℚ)) (a := (-900904902539/500000000000 : ℚ))
      (b := (-11270222133/62500000000 : ℚ)) (t := (7507439570733/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_09 :
    Real.log 2 * nodeT 51 * nodeT 9 ≤
      Real.binEntropy (nodeX 51 * nodeX 9 + nodeF 51 * nodeF 9) := by
  have hp : Real.log ((297/1600 : ℚ) : ℝ) ≤ ((-842013384711/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1303/1600 : ℚ) : ℝ) ≤ ((-2053343311/10000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (297/1600 : ℚ)) (a := (-842013384711/500000000000 : ℚ))
      (b := (-2053343311/10000000000 : ℚ)) (t := (16110308570199/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_10 :
    Real.log 2 * nodeT 51 * nodeT 10 ≤
      Real.binEntropy (nodeX 51 * nodeX 10 + nodeF 51 * nodeF 10) := by
  have hp : Real.log ((33/160 : ℚ) : ℝ) ≤ ((-394666563441/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((127/160 : ℚ) : ℝ) ≤ ((-57746682193/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33/160 : ℚ)) (a := (-394666563441/250000000000 : ℚ))
      (b := (-57746682193/250000000000 : ℚ)) (t := (8557388407143/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_11 :
    Real.log 2 * nodeT 51 * nodeT 11 ≤
      Real.binEntropy (nodeX 51 * nodeX 11 + nodeF 51 * nodeF 11) := by
  have hp : Real.log ((363/1600 : ℚ) : ℝ) ≤ ((-37083901849/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1237/1600 : ℚ) : ℝ) ≤ ((-32164316979/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (363/1600 : ℚ)) (a := (-37083901849/25000000000 : ℚ))
      (b := (-32164316979/125000000000 : ℚ)) (t := (18035437376517/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_12 :
    Real.log 2 * nodeT 51 * nodeT 12 ≤
      Real.binEntropy (nodeX 51 * nodeX 12 + nodeF 51 * nodeF 12) := by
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
      (b := (-71088570589/250000000000 : ℚ)) (t := (18878053460967/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_13 :
    Real.log 2 * nodeT 51 * nodeT 13 ≤
      Real.binEntropy (nodeX 51 * nodeX 13 + nodeF 51 * nodeF 13) := by
  have hp : Real.log ((429/1600 : ℚ) : ℝ) ≤ ((-82268874331/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1171/1600 : ℚ) : ℝ) ≤ ((-312145544627/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (429/1600 : ℚ)) (a := (-82268874331/62500000000 : ℚ))
      (b := (-312145544627/1000000000000 : ℚ)) (t := (9823667723607/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_14 :
    Real.log 2 * nodeT 51 * nodeT 14 ≤
      Real.binEntropy (nodeX 51 * nodeX 14 + nodeF 51 * nodeF 14) := by
  have hp : Real.log ((231/800 : ℚ) : ℝ) ≤ ((-1242194017143/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((569/800 : ℚ) : ℝ) ≤ ((-170365646769/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (231/800 : ℚ)) (a := (-1242194017143/1000000000000 : ℚ))
      (b := (-170365646769/500000000000 : ℚ)) (t := (10173590462409/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_15 :
    Real.log 2 * nodeT 51 * nodeT 15 ≤
      Real.binEntropy (nodeX 51 * nodeX 15 + nodeF 51 * nodeF 15) := by
  have hp : Real.log ((99/320 : ℚ) : ℝ) ≤ ((-146650143207/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((221/320 : ℚ) : ℝ) ≤ ((-370158294273/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (99/320 : ℚ)) (a := (-146650143207/125000000000 : ℚ))
      (b := (-370158294273/1000000000000 : ℚ)) (t := (20980841053851/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_16 :
    Real.log 2 * nodeT 51 * nodeT 16 ≤
      Real.binEntropy (nodeX 51 * nodeX 16 + nodeF 51 * nodeF 16) := by
  have hp : Real.log ((33/100 : ℚ) : ℝ) ≤ ((-554331312259/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((67/100 : ℚ) : ℝ) ≤ ((-200238783297/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33/100 : ℚ)) (a := (-554331312259/500000000000 : ℚ))
      (b := (-200238783297/500000000000 : ℚ)) (t := (4310208829401/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_17 :
    Real.log 2 * nodeT 51 * nodeT 17 ≤
      Real.binEntropy (nodeX 51 * nodeX 17 + nodeF 51 * nodeF 17) := by
  have hp : Real.log ((561/1600 : ℚ) : ℝ) ≤ ((-524019001351/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1039/1600 : ℚ) : ℝ) ≤ ((-3453959337/8000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (561/1600 : ℚ)) (a := (-524019001351/500000000000 : ℚ))
      (b := (-3453959337/8000000000 : ℚ)) (t := (22060093109331/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_18 :
    Real.log 2 * nodeT 51 * nodeT 18 ≤
      Real.binEntropy (nodeX 51 * nodeX 18 + nodeF 51 * nodeF 18) := by
  have hp : Real.log ((297/800 : ℚ) : ℝ) ≤ ((-495439794431/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((503/800 : ℚ) : ℝ) ≤ ((-92804311513/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (297/800 : ℚ)) (a := (-495439794431/500000000000 : ℚ))
      (b := (-92804311513/200000000000 : ℚ)) (t := (5627480024889/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_19 :
    Real.log 2 * nodeT 51 * nodeT 19 ≤
      Real.binEntropy (nodeX 51 * nodeX 19 + nodeF 51 * nodeF 19) := by
  have hp : Real.log ((627/1600 : ℚ) : ℝ) ≤ ((-936812367591/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((973/1600 : ℚ) : ℝ) ≤ ((-248687413019/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (627/1600 : ℚ)) (a := (-936812367591/1000000000000 : ℚ))
      (b := (-248687413019/500000000000 : ℚ)) (t := (4580430614859/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_20 :
    Real.log 2 * nodeT 51 * nodeT 20 ≤
      Real.binEntropy (nodeX 51 * nodeX 20 + nodeF 51 * nodeF 20) := by
  have hp : Real.log ((33/80 : ℚ) : ℝ) ≤ ((-221379768301/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((47/80 : ℚ) : ℝ) ≤ ((-831060989/1562500000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33/80 : ℚ)) (a := (-221379768301/250000000000 : ℚ))
      (b := (-831060989/1562500000 : ℚ)) (t := (4647630762663/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_21 :
    Real.log 2 * nodeT 51 * nodeT 21 ≤
      Real.binEntropy (nodeX 51 * nodeX 21 + nodeF 51 * nodeF 21) := by
  have hp : Real.log ((693/1600 : ℚ) : ℝ) ≤ ((-418364454517/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((907/1600 : ℚ) : ℝ) ≤ ((-567616458109/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (693/1600 : ℚ)) (a := (-418364454517/500000000000 : ℚ))
      (b := (-567616458109/1000000000000 : ℚ)) (t := (11738059146003/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_22 :
    Real.log 2 * nodeT 51 * nodeT 22 ≤
      Real.binEntropy (nodeX 51 * nodeX 22 + nodeF 51 * nodeF 22) := by
  have hp : Real.log ((1749/4000 : ℚ) : ℝ) ≤ ((-20681254127/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2251/4000 : ℚ) : ℝ) ≤ ((-71864974899/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1749/4000 : ℚ)) (a := (-20681254127/25000000000 : ℚ))
      (b := (-71864974899/125000000000 : ℚ)) (t := (11756857885893/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_23 :
    Real.log 2 * nodeT 51 * nodeT 23 ≤
      Real.binEntropy (nodeX 51 * nodeX 23 + nodeF 51 * nodeF 23) := by
  have hp : Real.log ((891/2000 : ℚ) : ℝ) ≤ ((-202139508017/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1109/2000 : ℚ) : ℝ) ≤ ((-147422118047/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (891/2000 : ℚ)) (a := (-202139508017/250000000000 : ℚ))
      (b := (-147422118047/250000000000 : ℚ)) (t := (2947440405537/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_24 :
    Real.log 2 * nodeT 51 * nodeT 24 ≤
      Real.binEntropy (nodeX 51 * nodeX 24 + nodeF 51 * nodeF 24) := by
  have hp : Real.log ((363/800 : ℚ) : ℝ) ≤ ((-3951044467/5000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((437/800 : ℚ) : ℝ) ≤ ((-604678532569/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (363/800 : ℚ)) (a := (-3951044467/5000000000 : ℚ))
      (b := (-604678532569/1000000000000 : ℚ)) (t := (23634358051563/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_25 :
    Real.log 2 * nodeT 51 * nodeT 25 ≤
      Real.binEntropy (nodeX 51 * nodeX 25 + nodeF 51 * nodeF 25) := by
  have hp : Real.log ((231/500 : ℚ) : ℝ) ≤ ((-772190387897/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((269/500 : ℚ) : ℝ) ≤ ((-619896718817/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (231/500 : ℚ)) (a := (-772190387897/1000000000000 : ℚ))
      (b := (-619896718817/1000000000000 : ℚ)) (t := (11838707266653/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_26 :
    Real.log 2 * nodeT 51 * nodeT 26 ≤
      Real.binEntropy (nodeX 51 * nodeX 26 + nodeF 51 * nodeF 26) := by
  have hp : Real.log ((1881/4000 : ℚ) : ℝ) ≤ ((-754490810797/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2119/4000 : ℚ) : ℝ) ≤ ((-63535008183/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1881/4000 : ℚ)) (a := (-754490810797/1000000000000 : ℚ))
      (b := (-63535008183/100000000000 : ℚ)) (t := (11855699806503/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_27 :
    Real.log 2 * nodeT 51 * nodeT 27 ≤
      Real.binEntropy (nodeX 51 * nodeX 27 + nodeF 51 * nodeF 27) := by
  have hp : Real.log ((759/1600 : ℚ) : ℝ) ≤ ((-745757130829/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((841/1600 : ℚ) : ℝ) ≤ ((-643167248251/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (759/1600 : ℚ)) (a := (-745757130829/1000000000000 : ℚ))
      (b := (-643167248251/1000000000000 : ℚ)) (t := (23725388157/25000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_28 :
    Real.log 2 * nodeT 51 * nodeT 28 ≤
      Real.binEntropy (nodeX 51 * nodeX 28 + nodeF 51 * nodeF 28) := by
  have hp : Real.log ((957/2000 : ℚ) : ℝ) ≤ ((-368549534043/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1043/2000 : ℚ) : ℝ) ≤ ((-325523002269/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (957/2000 : ℚ)) (a := (-368549534043/500000000000 : ℚ))
      (b := (-325523002269/500000000000 : ℚ)) (t := (11868257649939/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_29 :
    Real.log 2 * nodeT 51 * nodeT 29 ≤
      Real.binEntropy (nodeX 51 * nodeX 29 + nodeF 51 * nodeF 29) := by
  have hp : Real.log ((1947/4000 : ℚ) : ℝ) ≤ ((-360002317363/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2053/4000 : ℚ) : ℝ) ≤ ((-16674805577/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1947/4000 : ℚ)) (a := (-360002317363/500000000000 : ℚ))
      (b := (-16674805577/25000000000 : ℚ)) (t := (2375374074447/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_30 :
    Real.log 2 * nodeT 51 * nodeT 30 ≤
      Real.binEntropy (nodeX 51 * nodeX 30 + nodeF 51 * nodeF 30) := by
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
      (b := (-683196849703/1000000000000 : ℚ)) (t := (11880401968629/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_31 :
    Real.log 2 * nodeT 51 * nodeT 31 ≤
      Real.binEntropy (nodeX 51 * nodeX 31 + nodeF 51 * nodeF 31) := by
  have hp : Real.log ((2013/4000 : ℚ) : ℝ) ≤ ((-686668214459/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1987/4000 : ℚ) : ℝ) ≤ ((-699668397547/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2013/4000 : ℚ)) (a := (-686668214459/1000000000000 : ℚ))
      (b := (-699668397547/1000000000000 : ℚ)) (t := (185655974901/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_32 :
    Real.log 2 * nodeT 51 * nodeT 32 ≤
      Real.binEntropy (nodeX 51 * nodeX 32 + nodeF 51 * nodeF 32) := by
  have hp : Real.log ((1023/2000 : ℚ) : ℝ) ≤ ((-670407693587/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((977/2000 : ℚ) : ℝ) ≤ ((-89551975937/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1023/2000 : ℚ)) (a := (-670407693587/1000000000000 : ℚ))
      (b := (-89551975937/125000000000 : ℚ)) (t := (118826573421/125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_33 :
    Real.log 2 * nodeT 51 * nodeT 33 ≤
      Real.binEntropy (nodeX 51 * nodeX 33 + nodeF 51 * nodeF 33) := by
  have hp : Real.log ((33/64 : ℚ) : ℝ) ≤ ((-66237552189/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((31/64 : ℚ) : ℝ) ≤ ((-724895878871/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33/64 : ℚ)) (a := (-66237552189/100000000000 : ℚ))
      (b := (-724895878871/1000000000000 : ℚ)) (t := (11882797560261/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_34 :
    Real.log 2 * nodeT 51 * nodeT 34 ≤
      Real.binEntropy (nodeX 51 * nodeX 34 + nodeF 51 * nodeF 34) := by
  have hp : Real.log ((2079/4000 : ℚ) : ℝ) ≤ ((-654407352241/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1921/4000 : ℚ) : ℝ) ≤ ((-73344847733/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2079/4000 : ℚ)) (a := (-654407352241/1000000000000 : ℚ))
      (b := (-73344847733/100000000000 : ℚ)) (t := (11882864104473/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_35 :
    Real.log 2 * nodeT 51 * nodeT 35 ≤
      Real.binEntropy (nodeX 51 * nodeX 35 + nodeF 51 * nodeF 35) := by
  have hp : Real.log ((66/125 : ℚ) : ℝ) ≤ ((-79832374409/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((59/125 : ℚ) : ℝ) ≤ ((-750776293393/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (66/125 : ℚ)) (a := (-79832374409/125000000000 : ℚ))
      (b := (-750776293393/1000000000000 : ℚ)) (t := (23765787623421/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_36 :
    Real.log 2 * nodeT 51 * nodeT 36 ≤
      Real.binEntropy (nodeX 51 * nodeX 36 + nodeF 51 * nodeF 36) := by
  have hp : Real.log ((429/800 : ℚ) : ℝ) ≤ ((-19473587773/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((371/800 : ℚ) : ℝ) ≤ ((-768409665057/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (429/800 : ℚ)) (a := (-19473587773/31250000000 : ℚ))
      (b := (-768409665057/1000000000000 : ℚ)) (t := (23765787623421/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_37 :
    Real.log 2 * nodeT 51 * nodeT 37 ≤
      Real.binEntropy (nodeX 51 * nodeX 37 + nodeF 51 * nodeF 37) := by
  have hp : Real.log ((1089/2000 : ℚ) : ℝ) ≤ ((-303943668303/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((911/2000 : ℚ) : ℝ) ≤ ((-786359562279/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1089/2000 : ℚ)) (a := (-303943668303/500000000000 : ℚ))
      (b := (-786359562279/1000000000000 : ℚ)) (t := (11882864104473/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_38 :
    Real.log 2 * nodeT 51 * nodeT 38 ≤
      Real.binEntropy (nodeX 51 * nodeX 38 + nodeF 51 * nodeF 38) := by
  have hp : Real.log ((2211/4000 : ℚ) : ℝ) ≤ ((-592849459241/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1789/4000 : ℚ) : ℝ) ≤ ((-80463755659/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2211/4000 : ℚ)) (a := (-592849459241/1000000000000 : ℚ))
      (b := (-80463755659/100000000000 : ℚ)) (t := (118826573421/125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_39 :
    Real.log 2 * nodeT 51 * nodeT 39 ≤
      Real.binEntropy (nodeX 51 * nodeX 39 + nodeF 51 * nodeF 39) := by
  have hp : Real.log ((891/1600 : ℚ) : ℝ) ≤ ((-292707240377/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((709/1600 : ℚ) : ℝ) ≤ ((-203475845423/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (891/1600 : ℚ)) (a := (-292707240377/500000000000 : ℚ))
      (b := (-203475845423/250000000000 : ℚ)) (t := (4752960743943/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_40 :
    Real.log 2 * nodeT 51 * nodeT 40 ≤
      Real.binEntropy (nodeX 51 * nodeX 40 + nodeF 51 * nodeF 40) := by
  have hp : Real.log ((561/1000 : ℚ) : ℝ) ≤ ((-36127148341/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((439/1000 : ℚ) : ℝ) ≤ ((-823255865903/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (561/1000 : ℚ)) (a := (-36127148341/62500000000 : ℚ))
      (b := (-823255865903/1000000000000 : ℚ)) (t := (185655974901/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_41 :
    Real.log 2 * nodeT 51 * nodeT 41 ≤
      Real.binEntropy (nodeX 51 * nodeX 41 + nodeF 51 * nodeF 41) := by
  have hp : Real.log ((2277/4000 : ℚ) : ℝ) ≤ ((-112687114807/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1723/4000 : ℚ) : ℝ) ≤ ((-842227403571/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2277/4000 : ℚ)) (a := (-112687114807/200000000000 : ℚ))
      (b := (-842227403571/1000000000000 : ℚ)) (t := (11880401968629/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_42 :
    Real.log 2 * nodeT 51 * nodeT 42 ≤
      Real.binEntropy (nodeX 51 * nodeX 42 + nodeF 51 * nodeF 42) := by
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
      (b := (-861565832181/1000000000000 : ℚ)) (t := (23754660480543/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_43 :
    Real.log 2 * nodeT 51 * nodeT 43 ≤
      Real.binEntropy (nodeX 51 * nodeX 43 + nodeF 51 * nodeF 43) := by
  have hp : Real.log ((2343/4000 : ℚ) : ℝ) ≤ ((-534862201591/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1657/4000 : ℚ) : ℝ) ≤ ((-55080351417/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2343/4000 : ℚ)) (a := (-534862201591/1000000000000 : ℚ))
      (b := (-55080351417/62500000000 : ℚ)) (t := (11872036410549/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_44 :
    Real.log 2 * nodeT 51 * nodeT 44 ≤
      Real.binEntropy (nodeX 51 * nodeX 44 + nodeF 51 * nodeF 44) := by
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
      (b := (-901402119377/1000000000000 : ℚ)) (t := (23727268030989/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_45 :
    Real.log 2 * nodeT 51 * nodeT 45 ≤
      Real.binEntropy (nodeX 51 * nodeX 45 + nodeF 51 * nodeF 45) := by
  have hp : Real.log ((957/1600 : ℚ) : ℝ) ≤ ((-513955516771/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((643/1600 : ℚ) : ℝ) ≤ ((-911614183987/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (957/1600 : ℚ)) (a := (-513955516771/1000000000000 : ℚ))
      (b := (-911614183987/1000000000000 : ℚ)) (t := (185280475419/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_46 :
    Real.log 2 * nodeT 51 * nodeT 46 ≤
      Real.binEntropy (nodeX 51 * nodeX 46 + nodeF 51 * nodeF 46) := by
  have hp : Real.log ((2409/4000 : ℚ) : ℝ) ≤ ((-126770659371/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1591/4000 : ℚ) : ℝ) ≤ ((-921931611761/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2409/4000 : ℚ)) (a := (-126770659371/250000000000 : ℚ))
      (b := (-921931611761/1000000000000 : ℚ)) (t := (1481385858333/1562500000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_47 :
    Real.log 2 * nodeT 51 * nodeT 47 ≤
      Real.binEntropy (nodeX 51 * nodeX 47 + nodeF 51 * nodeF 47) := by
  have hp : Real.log ((1221/2000 : ℚ) : ℝ) ≤ ((-123369246357/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((779/2000 : ℚ) : ℝ) ≤ ((-235722853417/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1221/2000 : ℚ)) (a := (-123369246357/250000000000 : ℚ))
      (b := (-235722853417/250000000000 : ℚ)) (t := (5916595613397/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_48 :
    Real.log 2 * nodeT 51 * nodeT 48 ≤
      Real.binEntropy (nodeX 51 * nodeX 48 + nodeF 51 * nodeF 48) := by
  have hp : Real.log ((99/160 : ℚ) : ℝ) ≤ ((-60006745637/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((61/160 : ℚ) : ℝ) ≤ ((-964299951057/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (99/160 : ℚ)) (a := (-60006745637/125000000000 : ℚ))
      (b := (-964299951057/1000000000000 : ℚ)) (t := (4723429373289/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_49 :
    Real.log 2 * nodeT 51 * nodeT 49 ≤
      Real.binEntropy (nodeX 51 * nodeX 49 + nodeF 51 * nodeF 49) := by
  have hp : Real.log ((1023/1600 : ℚ) : ℝ) ≤ ((-447264142273/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((577/1600 : ℚ) : ℝ) ≤ ((-254979160429/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1023/1600 : ℚ)) (a := (-447264142273/1000000000000 : ℚ))
      (b := (-254979160429/250000000000 : ℚ)) (t := (1170681426189/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_50 :
    Real.log 2 * nodeT 51 * nodeT 50 ≤
      Real.binEntropy (nodeX 51 * nodeX 50 + nodeF 51 * nodeF 50) := by
  have hp : Real.log ((33/50 : ℚ) : ℝ) ≤ ((-207757721979/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((17/50 : ℚ) : ℝ) ≤ ((-134851207671/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (33/50 : ℚ)) (a := (-207757721979/500000000000 : ℚ))
      (b := (-134851207671/125000000000 : ℚ)) (t := (23074649931273/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_51_51 :
    Real.log 2 * nodeT 51 * nodeT 51 ≤
      Real.binEntropy (nodeX 51 * nodeX 51 + nodeF 51 * nodeF 51) := by
  have hp : Real.log ((1089/1600 : ℚ) : ℝ) ≤ ((-384743785291/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((511/1600 : ℚ) : ℝ) ≤ ((-1141389318021/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1089/1600 : ℚ)) (a := (-384743785291/1000000000000 : ℚ))
      (b := (-1141389318021/1000000000000 : ℚ)) (t := (5648127743241/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_51 (j : ℕ) (hj : j ≤ 51) :
    Real.log 2 * nodeT 51 * nodeT j ≤
      Real.binEntropy (nodeX 51 * nodeX j + nodeF 51 * nodeF j) := by
  interval_cases j
  · exact pair_51_00
  · exact pair_51_01
  · exact pair_51_02
  · exact pair_51_03
  · exact pair_51_04
  · exact pair_51_05
  · exact pair_51_06
  · exact pair_51_07
  · exact pair_51_08
  · exact pair_51_09
  · exact pair_51_10
  · exact pair_51_11
  · exact pair_51_12
  · exact pair_51_13
  · exact pair_51_14
  · exact pair_51_15
  · exact pair_51_16
  · exact pair_51_17
  · exact pair_51_18
  · exact pair_51_19
  · exact pair_51_20
  · exact pair_51_21
  · exact pair_51_22
  · exact pair_51_23
  · exact pair_51_24
  · exact pair_51_25
  · exact pair_51_26
  · exact pair_51_27
  · exact pair_51_28
  · exact pair_51_29
  · exact pair_51_30
  · exact pair_51_31
  · exact pair_51_32
  · exact pair_51_33
  · exact pair_51_34
  · exact pair_51_35
  · exact pair_51_36
  · exact pair_51_37
  · exact pair_51_38
  · exact pair_51_39
  · exact pair_51_40
  · exact pair_51_41
  · exact pair_51_42
  · exact pair_51_43
  · exact pair_51_44
  · exact pair_51_45
  · exact pair_51_46
  · exact pair_51_47
  · exact pair_51_48
  · exact pair_51_49
  · exact pair_51_50
  · exact pair_51_51

end Frankl.Certificate
