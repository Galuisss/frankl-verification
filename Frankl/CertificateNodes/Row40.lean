import Frankl.CertificateNodes.Row38

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_40_00 :
    Real.log 2 * nodeT 40 * nodeT 0 ≤
      Real.binEntropy (nodeX 40 * nodeX 0 + nodeF 40 * nodeF 0) := by
  have h : 0 ≤ nodeX 40 * nodeX 0 + nodeF 40 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 40 * nodeX 0 + nodeF 40 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_40_01 :
    Real.log 2 * nodeT 40 * nodeT 1 ≤
      Real.binEntropy (nodeX 40 * nodeX 1 + nodeF 40 * nodeF 1) := by
  have hp : Real.log ((8918817/400000000 : ℚ) : ℝ) ≤ ((-1901650616313/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((391081183/400000000 : ℚ) : ℝ) ≤ ((-4509875903/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8918817/400000000 : ℚ)) (a := (-1901650616313/500000000000 : ℚ))
      (b := (-4509875903/200000000000 : ℚ)) (t := (2298964051/19531250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_02 :
    Real.log 2 * nodeT 40 * nodeT 2 ≤
      Real.binEntropy (nodeX 40 * nodeX 2 + nodeF 40 * nodeF 2) := by
  have hp : Real.log ((8918817/200000000 : ℚ) : ℝ) ≤ ((-1555077026033/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((191081183/200000000 : ℚ) : ℝ) ≤ ((-22809493459/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8918817/200000000 : ℚ)) (a := (-1555077026033/500000000000 : ℚ))
      (b := (-22809493459/500000000000 : ℚ)) (t := (1300603231/6103515625 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_03 :
    Real.log 2 * nodeT 40 * nodeT 3 ≤
      Real.binEntropy (nodeX 40 * nodeX 3 + nodeF 40 * nodeF 3) := by
  have hp : Real.log ((26756451/400000000 : ℚ) : ℝ) ≤ ((-1352344471979/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((373243549/400000000 : ℚ) : ℝ) ≤ ((-69233394157/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26756451/400000000 : ℚ)) (a := (-1352344471979/500000000000 : ℚ))
      (b := (-69233394157/1000000000000 : ℚ)) (t := (23301257201/78125000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_04 :
    Real.log 2 * nodeT 40 * nodeT 4 ≤
      Real.binEntropy (nodeX 40 * nodeX 4 + nodeF 40 * nodeF 4) := by
  have hp : Real.log ((8918817/100000000 : ℚ) : ℝ) ≤ ((-1208503435753/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((91081183/100000000 : ℚ) : ℝ) ≤ ((-23354739073/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8918817/100000000 : ℚ)) (a := (-1208503435753/500000000000 : ℚ))
      (b := (-23354739073/250000000000 : ℚ)) (t := (146897233051/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_05 :
    Real.log 2 * nodeT 40 * nodeT 5 ≤
      Real.binEntropy (nodeX 40 * nodeX 5 + nodeF 40 * nodeF 5) := by
  have hp : Real.log ((8918817/80000000 : ℚ) : ℝ) ≤ ((-17139557189/7812500000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((71081183/80000000 : ℚ) : ℝ) ≤ ((-7387749269/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8918817/80000000 : ℚ)) (a := (-17139557189/7812500000 : ℚ))
      (b := (-7387749269/62500000000 : ℚ)) (t := (21868867217/48828125000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_06 :
    Real.log 2 * nodeT 40 * nodeT 6 ≤
      Real.binEntropy (nodeX 40 * nodeX 6 + nodeF 40 * nodeF 6) := by
  have hp : Real.log ((26756451/200000000 : ℚ) : ℝ) ≤ ((-1005770881699/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((173243549/200000000 : ℚ) : ℝ) ≤ ((-143618964377/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26756451/200000000 : ℚ)) (a := (-1005770881699/500000000000 : ℚ))
      (b := (-143618964377/1000000000000 : ℚ)) (t := (100490953577/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_07 :
    Real.log 2 * nodeT 40 * nodeT 7 ≤
      Real.binEntropy (nodeX 40 * nodeX 7 + nodeF 40 * nodeF 7) := by
  have hp : Real.log ((62431719/400000000 : ℚ) : ℝ) ≤ ((-1857391083571/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((337568281/400000000 : ℚ) : ℝ) ≤ ((-169696743181/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (62431719/400000000 : ℚ)) (a := (-1857391083571/1000000000000 : ℚ))
      (b := (-169696743181/1000000000000 : ℚ)) (t := (225189813469/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_08 :
    Real.log 2 * nodeT 40 * nodeT 8 ≤
      Real.binEntropy (nodeX 40 * nodeX 8 + nodeF 40 * nodeF 8) := by
  have hp : Real.log ((8918817/50000000 : ℚ) : ℝ) ≤ ((-861929845473/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((41081183/50000000 : ℚ) : ℝ) ≤ ((-196472823311/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8918817/50000000 : ℚ)) (a := (-861929845473/500000000000 : ℚ))
      (b := (-196472823311/1000000000000 : ℚ)) (t := (246772218313/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_09 :
    Real.log 2 * nodeT 40 * nodeT 9 ≤
      Real.binEntropy (nodeX 40 * nodeX 9 + nodeF 40 * nodeF 9) := by
  have hp : Real.log ((80269353/400000000 : ℚ) : ℝ) ≤ ((-160607665529/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((319730647/400000000 : ℚ) : ℝ) ≤ ((-6999551059/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (80269353/400000000 : ℚ)) (a := (-160607665529/100000000000 : ℚ))
      (b := (-6999551059/31250000000 : ℚ)) (t := (529551592939/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_10 :
    Real.log 2 * nodeT 40 * nodeT 10 ≤
      Real.binEntropy (nodeX 40 * nodeX 10 + nodeF 40 * nodeF 10) := by
  have hp : Real.log ((8918817/40000000 : ℚ) : ℝ) ≤ ((-93794758727/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((31081183/40000000 : ℚ) : ℝ) ≤ ((-7883652071/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8918817/40000000 : ℚ)) (a := (-93794758727/62500000000 : ℚ))
      (b := (-7883652071/31250000000 : ℚ)) (t := (281284411323/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_11 :
    Real.log 2 * nodeT 40 * nodeT 11 ≤
      Real.binEntropy (nodeX 40 * nodeX 11 + nodeF 40 * nodeF 11) := by
  have hp : Real.log ((98106987/400000000 : ℚ) : ℝ) ≤ ((-351351489957/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((301893013/400000000 : ℚ) : ℝ) ≤ ((-70347963521/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (98106987/400000000 : ℚ)) (a := (-351351489957/250000000000 : ℚ))
      (b := (-70347963521/250000000000 : ℚ)) (t := (592831263937/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_12 :
    Real.log 2 * nodeT 40 * nodeT 12 ≤
      Real.binEntropy (nodeX 40 * nodeX 12 + nodeF 40 * nodeF 12) := by
  have hp : Real.log ((26756451/100000000 : ℚ) : ℝ) ≤ ((-659197291419/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((73243549/100000000 : ℚ) : ℝ) ≤ ((-12455200409/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26756451/100000000 : ℚ)) (a := (-659197291419/500000000000 : ℚ))
      (b := (-12455200409/40000000000 : ℚ)) (t := (620528355387/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_13 :
    Real.log 2 * nodeT 40 * nodeT 13 ≤
      Real.binEntropy (nodeX 40 * nodeX 13 + nodeF 40 * nodeF 13) := by
  have hp : Real.log ((115944621/400000000 : ℚ) : ℝ) ≤ ((-247670375033/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((284055379/400000000 : ℚ) : ℝ) ≤ ((-171147665737/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (115944621/400000000 : ℚ)) (a := (-247670375033/200000000000 : ℚ))
      (b := (-171147665737/500000000000 : ℚ)) (t := (322907464427/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_14 :
    Real.log 2 * nodeT 40 * nodeT 14 ≤
      Real.binEntropy (nodeX 40 * nodeX 14 + nodeF 40 * nodeF 14) := by
  have hp : Real.log ((62431719/200000000 : ℚ) : ℝ) ≤ ((-1164243903011/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((137568281/200000000 : ℚ) : ℝ) ≤ ((-374196983607/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (62431719/200000000 : ℚ)) (a := (-1164243903011/1000000000000 : ℚ))
      (b := (-374196983607/1000000000000 : ℚ)) (t := (334409549749/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_15 :
    Real.log 2 * nodeT 40 * nodeT 15 ≤
      Real.binEntropy (nodeX 40 * nodeX 15 + nodeF 40 * nodeF 15) := by
  have hp : Real.log ((26756451/80000000 : ℚ) : ℝ) ≤ ((-273812757881/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((53243549/80000000 : ℚ) : ℝ) ≤ ((-407149982959/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (26756451/80000000 : ℚ)) (a := (-273812757881/250000000000 : ℚ))
      (b := (-407149982959/1000000000000 : ℚ)) (t := (689647734111/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_16 :
    Real.log 2 * nodeT 40 * nodeT 16 ≤
      Real.binEntropy (nodeX 40 * nodeX 16 + nodeF 40 * nodeF 16) := by
  have hp : Real.log ((8918817/25000000 : ℚ) : ℝ) ≤ ((-515356255193/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((16081183/25000000 : ℚ) : ℝ) ≤ ((-55153249271/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8918817/25000000 : ℚ)) (a := (-515356255193/500000000000 : ℚ))
      (b := (-55153249271/125000000000 : ℚ)) (t := (141678102661/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_17 :
    Real.log 2 * nodeT 40 * nodeT 17 ≤
      Real.binEntropy (nodeX 40 * nodeX 17 + nodeF 40 * nodeF 17) := by
  have hp : Real.log ((151619889/400000000 : ℚ) : ℝ) ≤ ((-97008788857/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((248380111/400000000 : ℚ) : ℝ) ≤ ((-476504268689/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (151619889/400000000 : ℚ)) (a := (-97008788857/100000000000 : ℚ))
      (b := (-476504268689/1000000000000 : ℚ)) (t := (725123134391/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_18 :
    Real.log 2 * nodeT 40 * nodeT 18 ≤
      Real.binEntropy (nodeX 40 * nodeX 18 + nodeF 40 * nodeF 18) := by
  have hp : Real.log ((80269353/200000000 : ℚ) : ℝ) ≤ ((-91292947473/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((119730647/200000000 : ℚ) : ℝ) ≤ ((-102614551001/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (80269353/200000000 : ℚ)) (a := (-91292947473/100000000000 : ℚ))
      (b := (-102614551001/200000000000 : ℚ)) (t := (184977277029/195312500000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_19 :
    Real.log 2 * nodeT 40 * nodeT 19 ≤
      Real.binEntropy (nodeX 40 * nodeX 19 + nodeF 40 * nodeF 19) := by
  have hp : Real.log ((169457523/400000000 : ℚ) : ℝ) ≤ ((-42943112673/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((230542477/400000000 : ℚ) : ℝ) ≤ ((-11020588393/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (169457523/400000000 : ℚ)) (a := (-42943112673/50000000000 : ℚ))
      (b := (-11020588393/20000000000 : ℚ)) (t := (150560389199/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_20 :
    Real.log 2 * nodeT 40 * nodeT 20 ≤
      Real.binEntropy (nodeX 40 * nodeX 20 + nodeF 40 * nodeF 20) := by
  have hp : Real.log ((8918817/20000000 : ℚ) : ℝ) ≤ ((-25236529971/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((11081183/20000000 : ℚ) : ℝ) ≤ ((-295241914489/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8918817/20000000 : ℚ)) (a := (-25236529971/31250000000 : ℚ))
      (b := (-295241914489/500000000000 : ℚ)) (t := (152769282043/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_21 :
    Real.log 2 * nodeT 40 * nodeT 21 ≤
      Real.binEntropy (nodeX 40 * nodeX 21 + nodeF 40 * nodeF 21) := by
  have hp : Real.log ((183057523/400000000 : ℚ) : ℝ) ≤ ((-390832055161/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((216942477/400000000 : ℚ) : ℝ) ≤ ((-305916155827/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (183057523/400000000 : ℚ)) (a := (-390832055161/500000000000 : ℚ))
      (b := (-305916155827/500000000000 : ℚ)) (t := (385834193783/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_22 :
    Real.log 2 * nodeT 40 * nodeT 22 ≤
      Real.binEntropy (nodeX 40 * nodeX 22 + nodeF 40 * nodeF 22) := by
  have hp : Real.log ((459984399/1000000000 : ℚ) : ℝ) ≤ ((-97070338161/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((540015601/1000000000 : ℚ) : ℝ) ≤ ((-616157249097/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (459984399/1000000000 : ℚ)) (a := (-97070338161/125000000000 : ℚ))
      (b := (-616157249097/1000000000000 : ℚ)) (t := (386452115073/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_23 :
    Real.log 2 * nodeT 40 * nodeT 23 ≤
      Real.binEntropy (nodeX 40 * nodeX 23 + nodeF 40 * nodeF 23) := by
  have hp : Real.log ((232332791/500000000 : ℚ) : ℝ) ≤ ((-766437310619/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((267667209/500000000 : ℚ) : ℝ) ≤ ((-62486364699/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (232332791/500000000 : ℚ)) (a := (-766437310619/1000000000000 : ℚ))
      (b := (-62486364699/100000000000 : ℚ)) (t := (96883418157/97656250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_24 :
    Real.log 2 * nodeT 40 * nodeT 24 ≤
      Real.binEntropy (nodeX 40 * nodeX 24 + nodeF 40 * nodeF 24) := by
  have hp : Real.log ((93869353/200000000 : ℚ) : ℝ) ≤ ((-75641341273/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((106130647/200000000 : ℚ) : ℝ) ≤ ((-158411628123/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (93869353/200000000 : ℚ)) (a := (-75641341273/100000000000 : ℚ))
      (b := (-158411628123/250000000000 : ℚ)) (t := (776869784943/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_25 :
    Real.log 2 * nodeT 40 * nodeT 25 ≤
      Real.binEntropy (nodeX 40 * nodeX 25 + nodeF 40 * nodeF 25) := by
  have hp : Real.log ((118506987/250000000 : ℚ) : ℝ) ≤ ((-186622249249/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((131493013/250000000 : ℚ) : ℝ) ≤ ((-160626800183/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (118506987/250000000 : ℚ)) (a := (-186622249249/250000000000 : ℚ))
      (b := (-160626800183/250000000000 : ℚ)) (t := (389142533433/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_26 :
    Real.log 2 * nodeT 40 * nodeT 26 ≤
      Real.binEntropy (nodeX 40 * nodeX 26 + nodeF 40 * nodeF 26) := by
  have hp : Real.log ((478709131/1000000000 : ℚ) : ℝ) ≤ ((-147332421637/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((521290869/1000000000 : ℚ) : ℝ) ≤ ((-40715443949/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (478709131/1000000000 : ℚ)) (a := (-147332421637/200000000000 : ℚ))
      (b := (-40715443949/62500000000 : ℚ)) (t := (389701084283/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_27 :
    Real.log 2 * nodeT 40 * nodeT 27 ≤
      Real.binEntropy (nodeX 40 * nodeX 27 + nodeF 40 * nodeF 27) := by
  have hp : Real.log ((192419889/400000000 : ℚ) : ℝ) ≤ ((-146356928207/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((207580111/400000000 : ℚ) : ℝ) ≤ ((-327973602417/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (192419889/400000000 : ℚ)) (a := (-146356928207/200000000000 : ℚ))
      (b := (-327973602417/500000000000 : ℚ)) (t := (779861977/781250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_28 :
    Real.log 2 * nodeT 40 * nodeT 28 ≤
      Real.binEntropy (nodeX 40 * nodeX 28 + nodeF 40 * nodeF 28) := by
  have hp : Real.log ((241695157/500000000 : ℚ) : ℝ) ≤ ((-363465424073/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((258304843/500000000 : ℚ) : ℝ) ≤ ((-660467648977/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (241695157/500000000 : ℚ)) (a := (-363465424073/500000000000 : ℚ))
      (b := (-660467648977/1000000000000 : ℚ)) (t := (390113865079/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_29 :
    Real.log 2 * nodeT 40 * nodeT 29 ≤
      Real.binEntropy (nodeX 40 * nodeX 29 + nodeF 40 * nodeF 29) := by
  have hp : Real.log ((488071497/1000000000 : ℚ) : ℝ) ≤ ((-717293373611/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((511928503/1000000000 : ℚ) : ℝ) ≤ ((-167392576567/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (488071497/1000000000 : ℚ)) (a := (-717293373611/1000000000000 : ℚ))
      (b := (-167392576567/250000000000 : ℚ)) (t := (78079393667/78125000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_30 :
    Real.log 2 * nodeT 40 * nodeT 30 ≤
      Real.binEntropy (nodeX 40 * nodeX 30 + nodeF 40 * nodeF 30) := by
  have hp : Real.log ((49062223069467/100000000000000 : ℚ) : ℝ) ≤ ((-356040417451/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((50937776930533/100000000000000 : ℚ) : ℝ) ≤ ((-26982614333/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49062223069467/100000000000000 : ℚ)) (a := (-356040417451/500000000000 : ℚ))
      (b := (-26982614333/40000000000 : ℚ)) (t := (390513053169/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_31 :
    Real.log 2 * nodeT 40 * nodeT 31 ≤
      Real.binEntropy (nodeX 40 * nodeX 31 + nodeF 40 * nodeF 31) := by
  have hp : Real.log ((49270616781607/100000000000000 : ℚ) : ℝ) ≤ ((-353921145553/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((50729383218393/100000000000000 : ℚ) : ℝ) ≤ ((-678664892603/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49270616781607/100000000000000 : ℚ)) (a := (-353921145553/500000000000 : ℚ))
      (b := (-678664892603/1000000000000 : ℚ)) (t := (6102578161/6103515625 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_32 :
    Real.log 2 * nodeT 40 * nodeT 32 ≤
      Real.binEntropy (nodeX 40 * nodeX 32 + nodeF 40 * nodeF 32) := by
  have hp : Real.log ((12369753153141/25000000000000 : ℚ) : ℝ) ≤ ((-703621593943/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12630246846859/25000000000000 : ℚ) : ℝ) ≤ ((-682781344207/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12369753153141/25000000000000 : ℚ)) (a := (-703621593943/1000000000000 : ℚ))
      (b := (-682781344207/1000000000000 : ℚ)) (t := (3905871881/3906250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_33 :
    Real.log 2 * nodeT 40 * nodeT 33 ≤
      Real.binEntropy (nodeX 40 * nodeX 33 + nodeF 40 * nodeF 33) := by
  have hp : Real.log ((49583211587451/100000000000000 : ℚ) : ℝ) ≤ ((-701517885609/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((50416788412549/100000000000000 : ℚ) : ℝ) ≤ ((-13696919259/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49583211587451/100000000000000 : ℚ)) (a := (-701517885609/1000000000000 : ℚ))
      (b := (-13696919259/20000000000 : ℚ)) (t := (390591797121/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_34 :
    Real.log 2 * nodeT 40 * nodeT 34 ≤
      Real.binEntropy (nodeX 40 * nodeX 34 + nodeF 40 * nodeF 34) := by
  have hp : Real.log ((49687408443521/100000000000000 : ℚ) : ℝ) ≤ ((-349709318109/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((50312591556479/100000000000000 : ℚ) : ℝ) ≤ ((-686914811051/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49687408443521/100000000000000 : ℚ)) (a := (-349709318109/500000000000 : ℚ))
      (b := (-686914811051/1000000000000 : ℚ)) (t := (390593984453/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_35 :
    Real.log 2 * nodeT 40 * nodeT 35 ≤
      Real.binEntropy (nodeX 40 * nodeX 35 + nodeF 40 * nodeF 35) := by
  have hp : Real.log ((24947902137239/50000000000000 : ℚ) : ℝ) ≤ ((-347616634719/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25052097862761/50000000000000 : ℚ) : ℝ) ≤ ((-43191589649/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24947902137239/50000000000000 : ℚ)) (a := (-347616634719/500000000000 : ℚ))
      (b := (-43191589649/62500000000 : ℚ)) (t := (781189921881/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_36 :
    Real.log 2 * nodeT 40 * nodeT 36 ≤
      Real.binEntropy (nodeX 40 * nodeX 36 + nodeF 40 * nodeF 36) := by
  have hp : Real.log ((25052098993309/50000000000000 : ℚ) : ℝ) ≤ ((-86383173657/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24947901006691/50000000000000 : ℚ) : ℝ) ≤ ((-347616657377/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25052098993309/50000000000000 : ℚ)) (a := (-86383173657/125000000000 : ℚ))
      (b := (-347616657377/500000000000 : ℚ)) (t := (781189921881/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_37 :
    Real.log 2 * nodeT 40 * nodeT 37 ≤
      Real.binEntropy (nodeX 40 * nodeX 37 + nodeF 40 * nodeF 37) := by
  have hp : Real.log ((2012503752703/4000000000000 : ℚ) : ℝ) ≤ ((-68691476611/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1987496247297/4000000000000 : ℚ) : ℝ) ≤ ((-174854670431/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2012503752703/4000000000000 : ℚ)) (a := (-68691476611/100000000000 : ℚ))
      (b := (-174854670431/250000000000 : ℚ)) (t := (390593984453/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_38 :
    Real.log 2 * nodeT 40 * nodeT 38 ≤
      Real.binEntropy (nodeX 40 * nodeX 38 + nodeF 40 * nodeF 38) := by
  have hp : Real.log ((12630247412133/25000000000000 : ℚ) : ℝ) ≤ ((-170695324863/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12369752587867/25000000000000 : ℚ) : ℝ) ≤ ((-703621639641/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12630247412133/25000000000000 : ℚ)) (a := (-170695324863/250000000000 : ℚ))
      (b := (-703621639641/1000000000000 : ℚ)) (t := (3905871881/3906250000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_39 :
    Real.log 2 * nodeT 40 * nodeT 39 ≤
      Real.binEntropy (nodeX 40 * nodeX 39 + nodeF 40 * nodeF 39) := by
  have hp : Real.log ((25312593252301/50000000000000 : ℚ) : ℝ) ≤ ((-680720976523/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24687406747699/50000000000000 : ℚ) : ℝ) ≤ ((-705729740079/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25312593252301/50000000000000 : ℚ)) (a := (-680720976523/1000000000000 : ℚ))
      (b := (-705729740079/1000000000000 : ℚ)) (t := (156231516123/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_40_40 :
    Real.log 2 * nodeT 40 * nodeT 40 ≤
      Real.binEntropy (nodeX 40 * nodeX 40 + nodeF 40 * nodeF 40) := by
  have hp : Real.log ((50729385479489/100000000000000 : ℚ) : ℝ) ≤ ((-21208276501/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49270614520511/100000000000000 : ℚ) : ℝ) ≤ ((-353921168499/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (50729385479489/100000000000000 : ℚ)) (a := (-21208276501/31250000000 : ℚ))
      (b := (-353921168499/500000000000 : ℚ)) (t := (6102578161/6103515625 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_40 (j : ℕ) (hj : j ≤ 40) :
    Real.log 2 * nodeT 40 * nodeT j ≤
      Real.binEntropy (nodeX 40 * nodeX j + nodeF 40 * nodeF j) := by
  interval_cases j
  · exact pair_40_00
  · exact pair_40_01
  · exact pair_40_02
  · exact pair_40_03
  · exact pair_40_04
  · exact pair_40_05
  · exact pair_40_06
  · exact pair_40_07
  · exact pair_40_08
  · exact pair_40_09
  · exact pair_40_10
  · exact pair_40_11
  · exact pair_40_12
  · exact pair_40_13
  · exact pair_40_14
  · exact pair_40_15
  · exact pair_40_16
  · exact pair_40_17
  · exact pair_40_18
  · exact pair_40_19
  · exact pair_40_20
  · exact pair_40_21
  · exact pair_40_22
  · exact pair_40_23
  · exact pair_40_24
  · exact pair_40_25
  · exact pair_40_26
  · exact pair_40_27
  · exact pair_40_28
  · exact pair_40_29
  · exact pair_40_30
  · exact pair_40_31
  · exact pair_40_32
  · exact pair_40_33
  · exact pair_40_34
  · exact pair_40_35
  · exact pair_40_36
  · exact pair_40_37
  · exact pair_40_38
  · exact pair_40_39
  · exact pair_40_40

end Frankl.Certificate
