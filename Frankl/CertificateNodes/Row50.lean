import Frankl.CertificateNodes.Row48

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_50_00 :
    Real.log 2 * nodeT 50 * nodeT 0 ≤
      Real.binEntropy (nodeX 50 * nodeX 0 + nodeF 50 * nodeF 0) := by
  have h : 0 ≤ nodeX 50 * nodeX 0 + nodeF 50 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 50 * nodeX 0 + nodeF 50 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_50_01 :
    Real.log 2 * nodeT 50 * nodeT 1 ≤
      Real.binEntropy (nodeX 50 * nodeX 1 + nodeF 50 * nodeF 1) := by
  have hp : Real.log ((1/50 : ℚ) : ℝ) ≤ ((-156480920217/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49/50 : ℚ) : ℝ) ≤ ((-10101353657/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/50 : ℚ)) (a := (-156480920217/40000000000 : ℚ))
      (b := (-10101353657/500000000000 : ℚ)) (t := (285731664223/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_02 :
    Real.log 2 * nodeT 50 * nodeT 2 ≤
      Real.binEntropy (nodeX 50 * nodeX 2 + nodeF 50 * nodeF 2) := by
  have hp : Real.log ((1/25 : ℚ) : ℝ) ≤ ((-643775164973/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24/25 : ℚ) : ℝ) ≤ ((-40821994517/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/25 : ℚ)) (a := (-643775164973/200000000000 : ℚ))
      (b := (-40821994517/1000000000000 : ℚ)) (t := (161648254363/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_03 :
    Real.log 2 * nodeT 50 * nodeT 3 ≤
      Real.binEntropy (nodeX 50 * nodeX 3 + nodeF 50 * nodeF 3) := by
  have hp : Real.log ((3/50 : ℚ) : ℝ) ≤ ((-2813410716757/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((47/50 : ℚ) : ℝ) ≤ ((-12375080743/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/50 : ℚ)) (a := (-2813410716757/1000000000000 : ℚ))
      (b := (-12375080743/200000000000 : ℚ)) (t := (2896046589173/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_04 :
    Real.log 2 * nodeT 50 * nodeT 4 ≤
      Real.binEntropy (nodeX 50 * nodeX 4 + nodeF 50 * nodeF 4) := by
  have hp : Real.log ((2/25 : ℚ) : ℝ) ≤ ((-505145728861/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23/25 : ℚ) : ℝ) ≤ ((-10422701117/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2/25 : ℚ)) (a := (-505145728861/200000000000 : ℚ))
      (b := (-10422701117/125000000000 : ℚ)) (t := (18257436801223/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_05 :
    Real.log 2 * nodeT 50 * nodeT 5 ≤
      Real.binEntropy (nodeX 50 * nodeX 5 + nodeF 50 * nodeF 5) := by
  have hp : Real.log ((1/10 : ℚ) : ℝ) ≤ ((-2302585092991/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((9/10 : ℚ) : ℝ) ≤ ((-52680257827/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/10 : ℚ)) (a := (-2302585092991/1000000000000 : ℚ))
      (b := (-52680257827/500000000000 : ℚ)) (t := (2718018936341/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_06 :
    Real.log 2 * nodeT 50 * nodeT 6 ≤
      Real.binEntropy (nodeX 50 * nodeX 6 + nodeF 50 * nodeF 6) := by
  have hp : Real.log ((3/25 : ℚ) : ℝ) ≤ ((-2120263536197/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((22/25 : ℚ) : ℝ) ≤ ((-63916685753/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/25 : ℚ)) (a := (-2120263536197/1000000000000 : ℚ))
      (b := (-63916685753/500000000000 : ℚ)) (t := (12489733100621/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_07 :
    Real.log 2 * nodeT 50 * nodeT 7 ≤
      Real.binEntropy (nodeX 50 * nodeX 7 + nodeF 50 * nodeF 7) := by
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
      (b := (-150822889731/1000000000000 : ℚ)) (t := (27988197614737/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_08 :
    Real.log 2 * nodeT 50 * nodeT 8 ≤
      Real.binEntropy (nodeX 50 * nodeX 8 + nodeF 50 * nodeF 8) := by
  have hp : Real.log ((4/25 : ℚ) : ℝ) ≤ ((-366516292749/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((21/25 : ℚ) : ℝ) ≤ ((-174353387141/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4/25 : ℚ)) (a := (-366516292749/200000000000 : ℚ))
      (b := (-174353387141/1000000000000 : ℚ)) (t := (30670612962349/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_09 :
    Real.log 2 * nodeT 50 * nodeT 9 ≤
      Real.binEntropy (nodeX 50 * nodeX 9 + nodeF 50 * nodeF 9) := by
  have hp : Real.log ((9/50 : ℚ) : ℝ) ≤ ((-214349803511/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((41/50 : ℚ) : ℝ) ≤ ((-1240318367/6250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/50 : ℚ)) (a := (-214349803511/125000000000 : ℚ))
      (b := (-1240318367/6250000000 : ℚ)) (t := (65816452361047/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_10 :
    Real.log 2 * nodeT 50 * nodeT 10 ≤
      Real.binEntropy (nodeX 50 * nodeX 10 + nodeF 50 * nodeF 10) := by
  have hp : Real.log ((1/5 : ℚ) : ℝ) ≤ ((-1609437912431/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((4/5 : ℚ) : ℝ) ≤ ((-223143551311/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/5 : ℚ)) (a := (-1609437912431/1000000000000 : ℚ))
      (b := (-223143551311/1000000000000 : ℚ)) (t := (34960034687079/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_11 :
    Real.log 2 * nodeT 50 * nodeT 11 ≤
      Real.binEntropy (nodeX 50 * nodeX 11 + nodeF 50 * nodeF 11) := by
  have hp : Real.log ((11/50 : ℚ) : ℝ) ≤ ((-757063866313/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((39/50 : ℚ) : ℝ) ≤ ((-49692271859/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11/50 : ℚ)) (a := (-757063866313/500000000000 : ℚ))
      (b := (-49692271859/200000000000 : ℚ)) (t := (73681301616901/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_12 :
    Real.log 2 * nodeT 50 * nodeT 12 ≤
      Real.binEntropy (nodeX 50 * nodeX 12 + nodeF 50 * nodeF 12) := by
  have hp : Real.log ((6/25 : ℚ) : ℝ) ≤ ((-1427116355637/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((19/25 : ℚ) : ℝ) ≤ ((-137218422849/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6/25 : ℚ)) (a := (-1427116355637/1000000000000 : ℚ))
      (b := (-137218422849/500000000000 : ℚ)) (t := (77123693867751/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_13 :
    Real.log 2 * nodeT 50 * nodeT 13 ≤
      Real.binEntropy (nodeX 50 * nodeX 13 + nodeF 50 * nodeF 13) := by
  have hp : Real.log ((13/50 : ℚ) : ℝ) ≤ ((-1347073647963/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((37/50 : ℚ) : ℝ) ≤ ((-15055254639/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13/50 : ℚ)) (a := (-1347073647963/1000000000000 : ℚ))
      (b := (-15055254639/50000000000 : ℚ)) (t := (40133244867671/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_14 :
    Real.log 2 * nodeT 50 * nodeT 14 ≤
      Real.binEntropy (nodeX 50 * nodeX 14 + nodeF 50 * nodeF 14) := by
  have hp : Real.log ((7/25 : ℚ) : ℝ) ≤ ((-1272965675809/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((18/25 : ℚ) : ℝ) ≤ ((-328504066969/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (7/25 : ℚ)) (a := (-1272965675809/1000000000000 : ℚ))
      (b := (-328504066969/1000000000000 : ℚ)) (t := (41562806143177/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_15 :
    Real.log 2 * nodeT 50 * nodeT 15 ≤
      Real.binEntropy (nodeX 50 * nodeX 15 + nodeF 50 * nodeF 15) := by
  have hp : Real.log ((3/10 : ℚ) : ℝ) ≤ ((-601986402161/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((7/10 : ℚ) : ℝ) ≤ ((-71334988787/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/10 : ℚ)) (a := (-601986402161/500000000000 : ℚ))
      (b := (-71334988787/200000000000 : ℚ)) (t := (85714343688603/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_16 :
    Real.log 2 * nodeT 50 * nodeT 16 ≤
      Real.binEntropy (nodeX 50 * nodeX 16 + nodeF 50 * nodeF 16) := by
  have hp : Real.log ((8/25 : ℚ) : ℝ) ≤ ((-227886856637/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((17/25 : ℚ) : ℝ) ≤ ((-48207810101/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (8/25 : ℚ)) (a := (-227886856637/200000000000 : ℚ))
      (b := (-48207810101/125000000000 : ℚ)) (t := (17608766017753/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_17 :
    Real.log 2 * nodeT 50 * nodeT 17 ≤
      Real.binEntropy (nodeX 50 * nodeX 17 + nodeF 50 * nodeF 17) := by
  have hp : Real.log ((17/50 : ℚ) : ℝ) ≤ ((-134851207671/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((33/50 : ℚ) : ℝ) ≤ ((-207757721979/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/50 : ℚ)) (a := (-134851207671/125000000000 : ℚ))
      (b := (-207757721979/500000000000 : ℚ)) (t := (90123479689043/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_18 :
    Real.log 2 * nodeT 50 * nodeT 18 ≤
      Real.binEntropy (nodeX 50 * nodeX 18 + nodeF 50 * nodeF 18) := by
  have hp : Real.log ((9/25 : ℚ) : ℝ) ≤ ((-127706405941/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((16/25 : ℚ) : ℝ) ≤ ((-3570296821/8000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (9/25 : ℚ)) (a := (-127706405941/125000000000 : ℚ))
      (b := (-3570296821/8000000000 : ℚ)) (t := (22990296514617/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_19 :
    Real.log 2 * nodeT 50 * nodeT 19 ≤
      Real.binEntropy (nodeX 50 * nodeX 19 + nodeF 50 * nodeF 19) := by
  have hp : Real.log ((19/50 : ℚ) : ℝ) ≤ ((-483792013129/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((31/50 : ℚ) : ℝ) ≤ ((-478035800939/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (19/50 : ℚ)) (a := (-483792013129/500000000000 : ℚ))
      (b := (-478035800939/1000000000000 : ℚ)) (t := (18712719998027/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_20 :
    Real.log 2 * nodeT 50 * nodeT 20 ≤
      Real.binEntropy (nodeX 50 * nodeX 20 + nodeF 50 * nodeF 20) := by
  have hp : Real.log ((2/5 : ℚ) : ℝ) ≤ ((-916290731871/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((3/5 : ℚ) : ℝ) ≤ ((-255412811881/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (2/5 : ℚ)) (a := (-916290731871/1000000000000 : ℚ))
      (b := (-255412811881/500000000000 : ℚ)) (t := (18987256969639/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_21 :
    Real.log 2 * nodeT 50 * nodeT 21 ≤
      Real.binEntropy (nodeX 50 * nodeX 21 + nodeF 50 * nodeF 21) := by
  have hp : Real.log ((21/50 : ℚ) : ℝ) ≤ ((-867500567701/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((29/50 : ℚ) : ℝ) ≤ ((-272363587719/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (21/50 : ℚ)) (a := (-867500567701/1000000000000 : ℚ))
      (b := (-272363587719/500000000000 : ℚ)) (t := (47954228016659/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_22 :
    Real.log 2 * nodeT 50 * nodeT 22 ≤
      Real.binEntropy (nodeX 50 * nodeX 22 + nodeF 50 * nodeF 22) := by
  have hp : Real.log ((53/125 : ℚ) : ℝ) ≤ ((-858021823747/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((72/125 : ℚ) : ℝ) ≤ ((-551647618283/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (53/125 : ℚ)) (a := (-858021823747/1000000000000 : ℚ))
      (b := (-551647618283/1000000000000 : ℚ)) (t := (48031027685829/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_23 :
    Real.log 2 * nodeT 50 * nodeT 23 ≤
      Real.binEntropy (nodeX 50 * nodeX 23 + nodeF 50 * nodeF 23) := by
  have hp : Real.log ((54/125 : ℚ) : ℝ) ≤ ((-167865938147/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((71/125 : ℚ) : ℝ) ≤ ((-565633860257/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (54/125 : ℚ)) (a := (-167865938147/200000000000 : ℚ))
      (b := (-565633860257/1000000000000 : ℚ)) (t := (12041362844961/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_24 :
    Real.log 2 * nodeT 50 * nodeT 24 ≤
      Real.binEntropy (nodeX 50 * nodeX 24 + nodeF 50 * nodeF 24) := by
  have hp : Real.log ((11/25 : ℚ) : ℝ) ≤ ((-410490276033/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((14/25 : ℚ) : ℝ) ≤ ((-579818495249/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (11/25 : ℚ)) (a := (-410490276033/500000000000 : ℚ))
      (b := (-579818495249/1000000000000 : ℚ)) (t := (96554922831339/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_25 :
    Real.log 2 * nodeT 50 * nodeT 25 ≤
      Real.binEntropy (nodeX 50 * nodeX 25 + nodeF 50 * nodeF 25) := by
  have hp : Real.log ((56/125 : ℚ) : ℝ) ≤ ((-200740511641/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((69/125 : ℚ) : ℝ) ≤ ((-297103616351/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (56/125 : ℚ)) (a := (-200740511641/250000000000 : ℚ))
      (b := (-297103616351/500000000000 : ℚ)) (t := (48365412086109/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_26 :
    Real.log 2 * nodeT 50 * nodeT 26 ≤
      Real.binEntropy (nodeX 50 * nodeX 26 + nodeF 50 * nodeF 26) := by
  have hp : Real.log ((57/125 : ℚ) : ℝ) ≤ ((-98157808683/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((68/125 : ℚ) : ℝ) ≤ ((-608806032123/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (57/125 : ℚ)) (a := (-98157808683/125000000000 : ℚ))
      (b := (-608806032123/1000000000000 : ℚ)) (t := (48434832773159/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_27 :
    Real.log 2 * nodeT 50 * nodeT 27 ≤
      Real.binEntropy (nodeX 50 * nodeX 27 + nodeF 50 * nodeF 27) := by
  have hp : Real.log ((23/50 : ℚ) : ℝ) ≤ ((-155305757899/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((27/50 : ℚ) : ℝ) ≤ ((-30809306971/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (23/50 : ℚ)) (a := (-155305757899/200000000000 : ℚ))
      (b := (-30809306971/50000000000 : ℚ)) (t := (96926813821/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_28 :
    Real.log 2 * nodeT 50 * nodeT 28 ≤
      Real.binEntropy (nodeX 50 * nodeX 28 + nodeF 50 * nodeF 28) := by
  have hp : Real.log ((58/125 : ℚ) : ℝ) ≤ ((-23995960211/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((67/125 : ℚ) : ℝ) ≤ ((-155905279477/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (58/125 : ℚ)) (a := (-23995960211/31250000000 : ℚ))
      (b := (-155905279477/250000000000 : ℚ)) (t := (48486136117267/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_29 :
    Real.log 2 * nodeT 50 * nodeT 29 ≤
      Real.binEntropy (nodeX 50 * nodeX 29 + nodeF 50 * nodeF 29) := by
  have hp : Real.log ((59/125 : ℚ) : ℝ) ≤ ((-750776293393/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((66/125 : ℚ) : ℝ) ≤ ((-79832374409/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (59/125 : ℚ)) (a := (-750776293393/1000000000000 : ℚ))
      (b := (-79832374409/125000000000 : ℚ)) (t := (9704264442191/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_30 :
    Real.log 2 * nodeT 50 * nodeT 30 ≤
      Real.binEntropy (nodeX 50 * nodeX 30 + nodeF 50 * nodeF 30) := by
  have hp : Real.log ((12/25 : ℚ) : ℝ) ≤ ((-733969175077/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((13/25 : ℚ) : ℝ) ≤ ((-653926467403/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12/25 : ℚ)) (a := (-733969175077/1000000000000 : ℚ))
      (b := (-653926467403/1000000000000 : ℚ)) (t := (48535750062837/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_31 :
    Real.log 2 * nodeT 50 * nodeT 31 ≤
      Real.binEntropy (nodeX 50 * nodeX 31 + nodeF 50 * nodeF 31) := by
  have hp : Real.log ((61/125 : ℚ) : ℝ) ≤ ((-1147903797/1600000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((64/125 : ℚ) : ℝ) ≤ ((-669430653939/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (61/125 : ℚ)) (a := (-1147903797/1600000000 : ℚ))
      (b := (-669430653939/1000000000000 : ℚ)) (t := (758471979253/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_32 :
    Real.log 2 * nodeT 50 * nodeT 32 ≤
      Real.binEntropy (nodeX 50 * nodeX 32 + nodeF 50 * nodeF 32) := by
  have hp : Real.log ((62/125 : ℚ) : ℝ) ≤ ((-350589676127/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((63/125 : ℚ) : ℝ) ≤ ((-685179010907/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (62/125 : ℚ)) (a := (-350589676127/500000000000 : ℚ))
      (b := (-685179010907/1000000000000 : ℚ)) (t := (485449640813/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_33 :
    Real.log 2 * nodeT 50 * nodeT 33 ≤
      Real.binEntropy (nodeX 50 * nodeX 33 + nodeF 50 * nodeF 33) := by
  have hp : Real.log ((1/2 : ℚ) : ℝ) ≤ ((-173286795139/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1/2 : ℚ) : ℝ) ≤ ((-173286795139/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1/2 : ℚ)) (a := (-173286795139/250000000000 : ℚ))
      (b := (-173286795139/250000000000 : ℚ)) (t := (48545536923333/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_34 :
    Real.log 2 * nodeT 50 * nodeT 34 ≤
      Real.binEntropy (nodeX 50 * nodeX 34 + nodeF 50 * nodeF 34) := by
  have hp : Real.log ((63/125 : ℚ) : ℝ) ≤ ((-685179010907/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((62/125 : ℚ) : ℝ) ≤ ((-350589676127/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (63/125 : ℚ)) (a := (-685179010907/1000000000000 : ℚ))
      (b := (-350589676127/500000000000 : ℚ)) (t := (48545808780569/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_35 :
    Real.log 2 * nodeT 50 * nodeT 35 ≤
      Real.binEntropy (nodeX 50 * nodeX 35 + nodeF 50 * nodeF 35) := by
  have hp : Real.log ((64/125 : ℚ) : ℝ) ≤ ((-669430653939/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((61/125 : ℚ) : ℝ) ≤ ((-1147903797/1600000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (64/125 : ℚ)) (a := (-669430653939/1000000000000 : ℚ))
      (b := (-1147903797/1600000000 : ℚ)) (t := (97091860290813/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_36 :
    Real.log 2 * nodeT 50 * nodeT 36 ≤
      Real.binEntropy (nodeX 50 * nodeX 36 + nodeF 50 * nodeF 36) := by
  have hp : Real.log ((13/25 : ℚ) : ℝ) ≤ ((-653926467403/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12/25 : ℚ) : ℝ) ≤ ((-733969175077/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13/25 : ℚ)) (a := (-653926467403/1000000000000 : ℚ))
      (b := (-733969175077/1000000000000 : ℚ)) (t := (97091860290813/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_37 :
    Real.log 2 * nodeT 50 * nodeT 37 ≤
      Real.binEntropy (nodeX 50 * nodeX 37 + nodeF 50 * nodeF 37) := by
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
      (b := (-750776293393/1000000000000 : ℚ)) (t := (48545808780569/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_38 :
    Real.log 2 * nodeT 50 * nodeT 38 ≤
      Real.binEntropy (nodeX 50 * nodeX 38 + nodeF 50 * nodeF 38) := by
  have hp : Real.log ((67/125 : ℚ) : ℝ) ≤ ((-155905279477/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((58/125 : ℚ) : ℝ) ≤ ((-23995960211/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (67/125 : ℚ)) (a := (-155905279477/250000000000 : ℚ))
      (b := (-23995960211/31250000000 : ℚ)) (t := (485449640813/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_39 :
    Real.log 2 * nodeT 50 * nodeT 39 ≤
      Real.binEntropy (nodeX 50 * nodeX 39 + nodeF 50 * nodeF 39) := by
  have hp : Real.log ((27/50 : ℚ) : ℝ) ≤ ((-30809306971/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23/50 : ℚ) : ℝ) ≤ ((-155305757899/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (27/50 : ℚ)) (a := (-30809306971/50000000000 : ℚ))
      (b := (-155305757899/200000000000 : ℚ)) (t := (19417568137479/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_40 :
    Real.log 2 * nodeT 50 * nodeT 40 ≤
      Real.binEntropy (nodeX 50 * nodeX 40 + nodeF 50 * nodeF 40) := by
  have hp : Real.log ((68/125 : ℚ) : ℝ) ≤ ((-608806032123/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((57/125 : ℚ) : ℝ) ≤ ((-98157808683/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (68/125 : ℚ)) (a := (-608806032123/1000000000000 : ℚ))
      (b := (-98157808683/125000000000 : ℚ)) (t := (758471979253/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_41 :
    Real.log 2 * nodeT 50 * nodeT 41 ≤
      Real.binEntropy (nodeX 50 * nodeX 41 + nodeF 50 * nodeF 41) := by
  have hp : Real.log ((69/125 : ℚ) : ℝ) ≤ ((-297103616351/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((56/125 : ℚ) : ℝ) ≤ ((-200740511641/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (69/125 : ℚ)) (a := (-297103616351/500000000000 : ℚ))
      (b := (-200740511641/250000000000 : ℚ)) (t := (48535750062837/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_42 :
    Real.log 2 * nodeT 50 * nodeT 42 ≤
      Real.binEntropy (nodeX 50 * nodeX 42 + nodeF 50 * nodeF 42) := by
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
      (b := (-410490276033/500000000000 : ℚ)) (t := (97046401877279/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_43 :
    Real.log 2 * nodeT 50 * nodeT 43 ≤
      Real.binEntropy (nodeX 50 * nodeX 43 + nodeF 50 * nodeF 43) := by
  have hp : Real.log ((71/125 : ℚ) : ℝ) ≤ ((-565633860257/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((54/125 : ℚ) : ℝ) ≤ ((-167865938147/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (71/125 : ℚ)) (a := (-565633860257/1000000000000 : ℚ))
      (b := (-167865938147/200000000000 : ℚ)) (t := (48501573724597/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_44 :
    Real.log 2 * nodeT 50 * nodeT 44 ≤
      Real.binEntropy (nodeX 50 * nodeX 44 + nodeF 50 * nodeF 44) := by
  have hp : Real.log ((72/125 : ℚ) : ℝ) ≤ ((-551647618283/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((53/125 : ℚ) : ℝ) ≤ ((-858021823747/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (72/125 : ℚ)) (a := (-551647618283/1000000000000 : ℚ))
      (b := (-858021823747/1000000000000 : ℚ)) (t := (96934493787917/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_45 :
    Real.log 2 * nodeT 50 * nodeT 45 ≤
      Real.binEntropy (nodeX 50 * nodeX 45 + nodeF 50 * nodeF 45) := by
  have hp : Real.log ((29/50 : ℚ) : ℝ) ≤ ((-272363587719/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((21/50 : ℚ) : ℝ) ≤ ((-867500567701/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (29/50 : ℚ)) (a := (-272363587719/500000000000 : ℚ))
      (b := (-867500567701/1000000000000 : ℚ)) (t := (756937927707/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_46 :
    Real.log 2 * nodeT 50 * nodeT 46 ≤
      Real.binEntropy (nodeX 50 * nodeX 46 + nodeF 50 * nodeF 46) := by
  have hp : Real.log ((73/125 : ℚ) : ℝ) ≤ ((-10757085923/20000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((52/125 : ℚ) : ℝ) ≤ ((-877070018717/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (73/125 : ℚ)) (a := (-10757085923/20000000000 : ℚ))
      (b := (-877070018717/1000000000000 : ℚ)) (t := (6051998405149/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_47 :
    Real.log 2 * nodeT 50 * nodeT 47 ≤
      Real.binEntropy (nodeX 50 * nodeX 47 + nodeF 50 * nodeF 47) := by
  have hp : Real.log ((74/125 : ℚ) : ℝ) ≤ ((-104849728819/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((51/125 : ℚ) : ℝ) ≤ ((-448244052287/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (74/125 : ℚ)) (a := (-104849728819/200000000000 : ℚ))
      (b := (-448244052287/500000000000 : ℚ)) (t := (24171438531541/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_48 :
    Real.log 2 * nodeT 50 * nodeT 48 ≤
      Real.binEntropy (nodeX 50 * nodeX 48 + nodeF 50 * nodeF 48) := by
  have hp : Real.log ((3/5 : ℚ) : ℝ) ≤ ((-255412811881/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((2/5 : ℚ) : ℝ) ≤ ((-916290731871/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (3/5 : ℚ)) (a := (-255412811881/500000000000 : ℚ))
      (b := (-916290731871/1000000000000 : ℚ)) (t := (19296921779817/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_49 :
    Real.log 2 * nodeT 50 * nodeT 49 ≤
      Real.binEntropy (nodeX 50 * nodeX 49 + nodeF 50 * nodeF 49) := by
  have hp : Real.log ((31/50 : ℚ) : ℝ) ≤ ((-478035800939/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((19/50 : ℚ) : ℝ) ≤ ((-483792013129/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (31/50 : ℚ)) (a := (-478035800939/1000000000000 : ℚ))
      (b := (-483792013129/500000000000 : ℚ)) (t := (4782658133517/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_50_50 :
    Real.log 2 * nodeT 50 * nodeT 50 ≤
      Real.binEntropy (nodeX 50 * nodeX 50 + nodeF 50 * nodeF 50) := by
  have hp : Real.log ((16/25 : ℚ) : ℝ) ≤ ((-3570296821/8000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((9/25 : ℚ) : ℝ) ≤ ((-127706405941/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (16/25 : ℚ)) (a := (-3570296821/8000000000 : ℚ))
      (b := (-127706405941/125000000000 : ℚ)) (t := (94268312200969/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_50 (j : ℕ) (hj : j ≤ 50) :
    Real.log 2 * nodeT 50 * nodeT j ≤
      Real.binEntropy (nodeX 50 * nodeX j + nodeF 50 * nodeF j) := by
  interval_cases j
  · exact pair_50_00
  · exact pair_50_01
  · exact pair_50_02
  · exact pair_50_03
  · exact pair_50_04
  · exact pair_50_05
  · exact pair_50_06
  · exact pair_50_07
  · exact pair_50_08
  · exact pair_50_09
  · exact pair_50_10
  · exact pair_50_11
  · exact pair_50_12
  · exact pair_50_13
  · exact pair_50_14
  · exact pair_50_15
  · exact pair_50_16
  · exact pair_50_17
  · exact pair_50_18
  · exact pair_50_19
  · exact pair_50_20
  · exact pair_50_21
  · exact pair_50_22
  · exact pair_50_23
  · exact pair_50_24
  · exact pair_50_25
  · exact pair_50_26
  · exact pair_50_27
  · exact pair_50_28
  · exact pair_50_29
  · exact pair_50_30
  · exact pair_50_31
  · exact pair_50_32
  · exact pair_50_33
  · exact pair_50_34
  · exact pair_50_35
  · exact pair_50_36
  · exact pair_50_37
  · exact pair_50_38
  · exact pair_50_39
  · exact pair_50_40
  · exact pair_50_41
  · exact pair_50_42
  · exact pair_50_43
  · exact pair_50_44
  · exact pair_50_45
  · exact pair_50_46
  · exact pair_50_47
  · exact pair_50_48
  · exact pair_50_49
  · exact pair_50_50

end Frankl.Certificate
