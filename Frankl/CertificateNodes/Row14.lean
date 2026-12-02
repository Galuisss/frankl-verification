import Frankl.CertificateNodes.Row12

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_14_00 :
    Real.log 2 * nodeT 14 * nodeT 0 ≤
      Real.binEntropy (nodeX 14 * nodeX 0 + nodeF 14 * nodeF 0) := by
  have h : 0 ≤ nodeX 14 * nodeX 0 + nodeF 14 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 14 * nodeX 0 + nodeF 14 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_14_01 :
    Real.log 2 * nodeT 14 * nodeT 1 ≤
      Real.binEntropy (nodeX 14 * nodeX 1 + nodeF 14 * nodeF 1) := by
  have hp : Real.log ((7/400 : ℚ) : ℝ) ≤ ((-4045554398049/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((393/400 : ℚ) : ℝ) ≤ ((-3530987047/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/400 : ℚ)) (a := (-4045554398049/1000000000000 : ℚ))
      (b := (-3530987047/200000000000 : ℚ)) (t := (125978809759/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_14_02 :
    Real.log 2 * nodeT 14 * nodeT 2 ≤
      Real.binEntropy (nodeX 14 * nodeX 2 + nodeF 14 * nodeF 2) := by
  have hp : Real.log ((7/200 : ℚ) : ℝ) ≤ ((-3352407217489/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((193/200 : ℚ) : ℝ) ≤ ((-890679441/25000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/200 : ℚ)) (a := (-3352407217489/1000000000000 : ℚ))
      (b := (-890679441/25000000000 : ℚ)) (t := (71270556379/390625000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_14_03 :
    Real.log 2 * nodeT 14 * nodeT 3 ≤
      Real.binEntropy (nodeX 14 * nodeX 3 + nodeF 14 * nodeF 3) := by
  have hp : Real.log ((21/400 : ℚ) : ℝ) ≤ ((-2946942109381/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((379/400 : ℚ) : ℝ) ≤ ((-26964171011/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/400 : ℚ)) (a := (-2946942109381/1000000000000 : ℚ))
      (b := (-26964171011/500000000000 : ℚ)) (t := (1276864093109/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_14_04 :
    Real.log 2 * nodeT 14 * nodeT 4 ≤
      Real.binEntropy (nodeX 14 * nodeX 4 + nodeF 14 * nodeF 4) := by
  have hp : Real.log ((7/100 : ℚ) : ℝ) ≤ ((-2659260036929/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((93/100 : ℚ) : ℝ) ≤ ((-72570692831/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/100 : ℚ)) (a := (-2659260036929/1000000000000 : ℚ))
      (b := (-72570692831/1000000000000 : ℚ)) (t := (8049685930759/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_14_05 :
    Real.log 2 * nodeT 14 * nodeT 5 ≤
      Real.binEntropy (nodeX 14 * nodeX 5 + nodeF 14 * nodeF 5) := by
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
      (b := (-45783596761/500000000000 : ℚ)) (t := (1198371876053/3125000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_14_06 :
    Real.log 2 * nodeT 14 * nodeT 6 ≤
      Real.binEntropy (nodeX 14 * nodeX 6 + nodeF 14 * nodeF 6) := by
  have hp : Real.log ((21/200 : ℚ) : ℝ) ≤ ((-2253794928821/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((179/200 : ℚ) : ℝ) ≤ ((-433326409/3906250000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/200 : ℚ)) (a := (-2253794928821/1000000000000 : ℚ))
      (b := (-433326409/3906250000 : ℚ)) (t := (5506711041293/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_14_07 :
    Real.log 2 * nodeT 14 * nodeT 7 ≤
      Real.binEntropy (nodeX 14 * nodeX 7 + nodeF 14 * nodeF 7) := by
  have hp : Real.log ((49/400 : ℚ) : ℝ) ≤ ((-1049822124497/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((351/400 : ℚ) : ℝ) ≤ ((-130678323639/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49/400 : ℚ)) (a := (-1049822124497/500000000000 : ℚ))
      (b := (-130678323639/1000000000000 : ℚ)) (t := (12339968803921/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_14_08 :
    Real.log 2 * nodeT 14 * nodeT 8 ≤
      Real.binEntropy (nodeX 14 * nodeX 8 + nodeF 14 * nodeF 8) := by
  have hp : Real.log ((7/50 : ℚ) : ℝ) ≤ ((-1966112856369/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((43/50 : ℚ) : ℝ) ≤ ((-150822889731/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/50 : ℚ)) (a := (-1966112856369/1000000000000 : ℚ))
      (b := (-150822889731/1000000000000 : ℚ)) (t := (13522643092717/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_14_09 :
    Real.log 2 * nodeT 14 * nodeT 9 ≤
      Real.binEntropy (nodeX 14 * nodeX 9 + nodeF 14 * nodeF 9) := by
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
      (b := (-10711351047/62500000000 : ℚ)) (t := (29018409120151/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_14_10 :
    Real.log 2 * nodeT 14 * nodeT 10 ≤
      Real.binEntropy (nodeX 14 * nodeX 10 + nodeF 14 * nodeF 10) := by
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
      (b := (-48092973161/250000000000 : ℚ)) (t := (15413844912807/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_14_11 :
    Real.log 2 * nodeT 14 * nodeT 11 ≤
      Real.binEntropy (nodeX 14 * nodeX 11 + nodeF 14 * nodeF 11) := by
  have hp : Real.log ((77/400 : ℚ) : ℝ) ≤ ((-1647659125251/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((323/400 : ℚ) : ℝ) ≤ ((-106906111941/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (77/400 : ℚ)) (a := (-1647659125251/1000000000000 : ℚ))
      (b := (-106906111941/500000000000 : ℚ)) (t := (32486013422533/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_14_12 :
    Real.log 2 * nodeT 14 * nodeT 12 ≤
      Real.binEntropy (nodeX 14 * nodeX 12 + nodeF 14 * nodeF 12) := by
  have hp : Real.log ((21/100 : ℚ) : ℝ) ≤ ((-1560647748261/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((79/100 : ℚ) : ℝ) ≤ ((-117861166759/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/100 : ℚ)) (a := (-1560647748261/1000000000000 : ℚ))
      (b := (-117861166759/500000000000 : ℚ)) (t := (34003760780583/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_14_13 :
    Real.log 2 * nodeT 14 * nodeT 13 ≤
      Real.binEntropy (nodeX 14 * nodeX 13 + nodeF 14 * nodeF 13) := by
  have hp : Real.log ((91/400 : ℚ) : ℝ) ≤ ((-370151260147/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((309/400 : ℚ) : ℝ) ≤ ((-258123270207/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (91/400 : ℚ)) (a := (-370151260147/250000000000 : ℚ))
      (b := (-258123270207/1000000000000 : ℚ)) (t := (17694708193943/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_14_14 :
    Real.log 2 * nodeT 14 * nodeT 14 ≤
      Real.binEntropy (nodeX 14 * nodeX 14 + nodeF 14 * nodeF 14) := by
  have hp : Real.log ((49/200 : ℚ) : ℝ) ≤ ((-703248534217/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((151/200 : ℚ) : ℝ) ≤ ((-28103752973/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49/200 : ℚ)) (a := (-703248534217/500000000000 : ℚ))
      (b := (-28103752973/100000000000 : ℚ)) (t := (18325000354441/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_14 (j : ℕ) (hj : j ≤ 14) :
    Real.log 2 * nodeT 14 * nodeT j ≤
      Real.binEntropy (nodeX 14 * nodeX j + nodeF 14 * nodeF j) := by
  interval_cases j
  · exact pair_14_00
  · exact pair_14_01
  · exact pair_14_02
  · exact pair_14_03
  · exact pair_14_04
  · exact pair_14_05
  · exact pair_14_06
  · exact pair_14_07
  · exact pair_14_08
  · exact pair_14_09
  · exact pair_14_10
  · exact pair_14_11
  · exact pair_14_12
  · exact pair_14_13
  · exact pair_14_14

end Frankl.Certificate
