import Frankl.CertificateNodes.Row40

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_42_00 :
    Real.log 2 * nodeT 42 * nodeT 0 ≤
      Real.binEntropy (nodeX 42 * nodeX 0 + nodeF 42 * nodeF 0) := by
  have h : 0 ≤ nodeX 42 * nodeX 0 + nodeF 42 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 42 * nodeX 0 + nodeF 42 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_42_01 :
    Real.log 2 * nodeT 42 * nodeT 1 ≤
      Real.binEntropy (nodeX 42 * nodeX 1 + nodeF 42 * nodeF 1) := by
  have hp : Real.log ((4336829/200000000 : ℚ) : ℝ) ≤ ((-766234786129/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((195663171/200000000 : ℚ) : ℝ) ≤ ((-10961350481/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4336829/200000000 : ℚ)) (a := (-766234786129/200000000000 : ℚ))
      (b := (-10961350481/500000000000 : ℚ)) (t := (294152183993/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_02 :
    Real.log 2 * nodeT 42 * nodeT 2 ≤
      Real.binEntropy (nodeX 42 * nodeX 2 + nodeF 42 * nodeF 2) := by
  have hp : Real.log ((4336829/100000000 : ℚ) : ℝ) ≤ ((-627605350017/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((95663171/100000000 : ℚ) : ℝ) ≤ ((-4433679963/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4336829/100000000 : ℚ)) (a := (-627605350017/200000000000 : ℚ))
      (b := (-4433679963/100000000000 : ℚ)) (t := (166412032733/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_03 :
    Real.log 2 * nodeT 42 * nodeT 3 ≤
      Real.binEntropy (nodeX 42 * nodeX 3 + nodeF 42 * nodeF 3) := by
  have hp : Real.log ((13010487/200000000 : ℚ) : ℝ) ≤ ((-2732561641977/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((186989513/200000000 : ℚ) : ℝ) ≤ ((-16816207869/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13010487/200000000 : ℚ)) (a := (-2732561641977/1000000000000 : ℚ))
      (b := (-16816207869/250000000000 : ℚ)) (t := (2981393159443/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_04 :
    Real.log 2 * nodeT 42 * nodeT 4 ≤
      Real.binEntropy (nodeX 42 * nodeX 4 + nodeF 42 * nodeF 4) := by
  have hp : Real.log ((4336829/50000000 : ℚ) : ℝ) ≤ ((-97795182781/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((45663171/50000000 : ℚ) : ℝ) ≤ ((-1134136483/12500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4336829/50000000 : ℚ)) (a := (-97795182781/40000000000 : ℚ))
      (b := (-1134136483/12500000000 : ℚ)) (t := (18795483950993/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_05 :
    Real.log 2 * nodeT 42 * nodeT 5 ≤
      Real.binEntropy (nodeX 42 * nodeX 5 + nodeF 42 * nodeF 5) := by
  have hp : Real.log ((4336829/40000000 : ℚ) : ℝ) ≤ ((-2221736018211/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((35663171/40000000 : ℚ) : ℝ) ≤ ((-57380461233/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4336829/40000000 : ℚ)) (a := (-2221736018211/1000000000000 : ℚ))
      (b := (-57380461233/500000000000 : ℚ)) (t := (2798119026931/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_06 :
    Real.log 2 * nodeT 42 * nodeT 6 ≤
      Real.binEntropy (nodeX 42 * nodeX 6 + nodeF 42 * nodeF 6) := by
  have hp : Real.log ((13010487/100000000 : ℚ) : ℝ) ≤ ((-2039414461417/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((86989513/100000000 : ℚ) : ℝ) ≤ ((-5575304593/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13010487/100000000 : ℚ)) (a := (-2039414461417/1000000000000 : ℚ))
      (b := (-5575304593/40000000000 : ℚ)) (t := (12857805868411/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_07 :
    Real.log 2 * nodeT 42 * nodeT 7 ≤
      Real.binEntropy (nodeX 42 * nodeX 7 + nodeF 42 * nodeF 7) := by
  have hp : Real.log ((30357803/200000000 : ℚ) : ℝ) ≤ ((-1885263781589/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((169642197/200000000 : ℚ) : ℝ) ≤ ((-164625871067/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (30357803/200000000 : ℚ)) (a := (-1885263781589/1000000000000 : ℚ))
      (b := (-164625871067/1000000000000 : ℚ)) (t := (28813010545367/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_08 :
    Real.log 2 * nodeT 42 * nodeT 8 ≤
      Real.binEntropy (nodeX 42 * nodeX 8 + nodeF 42 * nodeF 8) := by
  have hp : Real.log ((4336829/25000000 : ℚ) : ℝ) ≤ ((-350346477793/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((20663171/25000000 : ℚ) : ℝ) ≤ ((-47630721989/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4336829/25000000 : ℚ)) (a := (-350346477793/200000000000 : ℚ))
      (b := (-47630721989/250000000000 : ℚ)) (t := (31574476744859/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_09 :
    Real.log 2 * nodeT 42 * nodeT 9 ≤
      Real.binEntropy (nodeX 42 * nodeX 9 + nodeF 42 * nodeF 9) := by
  have hp : Real.log ((39031461/200000000 : ℚ) : ℝ) ≤ ((-1633949353309/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((160968539/200000000 : ℚ) : ℝ) ≤ ((-217108430593/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39031461/200000000 : ℚ)) (a := (-1633949353309/1000000000000 : ℚ))
      (b := (-217108430593/1000000000000 : ℚ)) (t := (67756064968577/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_10 :
    Real.log 2 * nodeT 42 * nodeT 10 ≤
      Real.binEntropy (nodeX 42 * nodeX 10 + nodeF 42 * nodeF 10) := by
  have hp : Real.log ((4336829/20000000 : ℚ) : ℝ) ≤ ((-1528588837651/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((15663171/20000000 : ℚ) : ℝ) ≤ ((-48884022613/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4336829/20000000 : ℚ)) (a := (-1528588837651/1000000000000 : ℚ))
      (b := (-48884022613/200000000000 : ℚ)) (t := (35990307842289/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_11 :
    Real.log 2 * nodeT 42 * nodeT 11 ≤
      Real.binEntropy (nodeX 42 * nodeX 11 + nodeF 42 * nodeF 11) := by
  have hp : Real.log ((47705119/200000000 : ℚ) : ℝ) ≤ ((-716639328923/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((152294881/200000000 : ℚ) : ℝ) ≤ ((-136249359251/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (47705119/200000000 : ℚ)) (a := (-716639328923/500000000000 : ℚ))
      (b := (-136249359251/500000000000 : ℚ)) (t := (75852691541891/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_12 :
    Real.log 2 * nodeT 42 * nodeT 12 ≤
      Real.binEntropy (nodeX 42 * nodeX 12 + nodeF 42 * nodeF 12) := by
  have hp : Real.log ((13010487/50000000 : ℚ) : ℝ) ≤ ((-1346267280857/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((36989513/50000000 : ℚ) : ℝ) ≤ ((-301388565387/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13010487/50000000 : ℚ)) (a := (-1346267280857/1000000000000 : ℚ))
      (b := (-301388565387/1000000000000 : ℚ)) (t := (79396531184241/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_13 :
    Real.log 2 * nodeT 42 * nodeT 13 ≤
      Real.binEntropy (nodeX 42 * nodeX 13 + nodeF 42 * nodeF 13) := by
  have hp : Real.log ((56378777/200000000 : ℚ) : ℝ) ≤ ((-1266224573183/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((143621223/200000000 : ℚ) : ℝ) ≤ ((-82784482093/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (56378777/200000000 : ℚ)) (a := (-1266224573183/1000000000000 : ℚ))
      (b := (-82784482093/250000000000 : ℚ)) (t := (41315972664961/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_14 :
    Real.log 2 * nodeT 42 * nodeT 14 ≤
      Real.binEntropy (nodeX 42 * nodeX 14 + nodeF 42 * nodeF 14) := by
  have hp : Real.log ((30357803/100000000 : ℚ) : ℝ) ≤ ((-119211660103/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((69642197/100000000 : ℚ) : ℝ) ≤ ((-361799523621/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (30357803/100000000 : ℚ)) (a := (-119211660103/100000000000 : ℚ))
      (b := (-361799523621/1000000000000 : ℚ)) (t := (42787663149407/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_15 :
    Real.log 2 * nodeT 42 * nodeT 15 ≤
      Real.binEntropy (nodeX 42 * nodeX 15 + nodeF 42 * nodeF 15) := by
  have hp : Real.log ((13010487/40000000 : ℚ) : ℝ) ≤ ((-1123123729543/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((26989513/40000000 : ℚ) : ℝ) ≤ ((-393431070963/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13010487/40000000 : ℚ)) (a := (-1123123729543/1000000000000 : ℚ))
      (b := (-393431070963/1000000000000 : ℚ)) (t := (88240347684573/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_16 :
    Real.log 2 * nodeT 42 * nodeT 16 ≤
      Real.binEntropy (nodeX 42 * nodeX 16 + nodeF 42 * nodeF 16) := by
  have hp : Real.log ((4336829/12500000 : ℚ) : ℝ) ≤ ((-211717041681/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((8163171/12500000 : ℚ) : ℝ) ≤ ((-213047973937/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4336829/12500000 : ℚ)) (a := (-211717041681/200000000000 : ℚ))
      (b := (-213047973937/500000000000 : ℚ)) (t := (18127696822223/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_17 :
    Real.log 2 * nodeT 42 * nodeT 17 ≤
      Real.binEntropy (nodeX 42 * nodeX 17 + nodeF 42 * nodeF 17) := by
  have hp : Real.log ((73726093/200000000 : ℚ) : ℝ) ≤ ((-997960586589/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((126273907/200000000 : ℚ) : ℝ) ≤ ((-22993197697/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (73726093/200000000 : ℚ)) (a := (-997960586589/1000000000000 : ℚ))
      (b := (-22993197697/50000000000 : ℚ)) (t := (92779421040613/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_18 :
    Real.log 2 * nodeT 42 * nodeT 18 ≤
      Real.binEntropy (nodeX 42 * nodeX 18 + nodeF 42 * nodeF 18) := by
  have hp : Real.log ((39031461/100000000 : ℚ) : ℝ) ≤ ((-940802172749/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((60968539/100000000 : ℚ) : ℝ) ≤ ((-494812208957/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (39031461/100000000 : ℚ)) (a := (-940802172749/1000000000000 : ℚ))
      (b := (-494812208957/1000000000000 : ℚ)) (t := (23667821166447/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_19 :
    Real.log 2 * nodeT 42 * nodeT 19 ≤
      Real.binEntropy (nodeX 42 * nodeX 19 + nodeF 42 * nodeF 19) := by
  have hp : Real.log ((82399751/200000000 : ℚ) : ℝ) ≤ ((-443367475739/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((117600249/200000000 : ℚ) : ℝ) ≤ ((-106205242747/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (82399751/200000000 : ℚ)) (a := (-443367475739/500000000000 : ℚ))
      (b := (-106205242747/200000000000 : ℚ)) (t := (19264184355757/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_20 :
    Real.log 2 * nodeT 42 * nodeT 20 ≤
      Real.binEntropy (nodeX 42 * nodeX 20 + nodeF 42 * nodeF 20) := by
  have hp : Real.log ((4336829/10000000 : ℚ) : ℝ) ≤ ((-835441657091/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((5663171/10000000 : ℚ) : ℝ) ≤ ((-284300555153/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4336829/10000000 : ℚ)) (a := (-835441657091/1000000000000 : ℚ))
      (b := (-284300555153/500000000000 : ℚ)) (t := (19546811939249/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_21 :
    Real.log 2 * nodeT 42 * nodeT 21 ≤
      Real.binEntropy (nodeX 42 * nodeX 21 + nodeF 42 * nodeF 21) := by
  have hp : Real.log ((89399751/200000000 : ℚ) : ℝ) ≤ ((-201299867401/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((110600249/200000000 : ℚ) : ℝ) ≤ ((-592395026103/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (89399751/200000000 : ℚ)) (a := (-201299867401/250000000000 : ℚ))
      (b := (-592395026103/1000000000000 : ℚ)) (t := (49367440396069/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_22 :
    Real.log 2 * nodeT 42 * nodeT 22 ≤
      Real.binEntropy (nodeX 42 * nodeX 22 + nodeF 42 * nodeF 22) := by
  have hp : Real.log ((224830963/500000000 : ℚ) : ℝ) ≤ ((-799259254119/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((275169037/500000000 : ℚ) : ℝ) ≤ ((-59722250959/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (224830963/500000000 : ℚ)) (a := (-799259254119/1000000000000 : ℚ))
      (b := (-59722250959/100000000000 : ℚ)) (t := (49446503353539/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_23 :
    Real.log 2 * nodeT 42 * nodeT 23 ≤
      Real.binEntropy (nodeX 42 * nodeX 23 + nodeF 42 * nodeF 23) := by
  have hp : Real.log ((113747067/250000000 : ℚ) : ℝ) ≤ ((-49217727811/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((136252933/250000000 : ℚ) : ℝ) ≤ ((-303473978971/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (113747067/250000000 : ℚ)) (a := (-49217727811/62500000000 : ℚ))
      (b := (-303473978971/500000000000 : ℚ)) (t := (12396222129351/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_24 :
    Real.log 2 * nodeT 42 * nodeT 24 ≤
      Real.binEntropy (nodeX 42 * nodeX 24 + nodeF 42 * nodeF 24) := by
  have hp : Real.log ((46031461/100000000 : ℚ) : ℝ) ≤ ((-77584508849/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((53968539/100000000 : ℚ) : ℝ) ≤ ((-123353784063/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (46031461/100000000 : ℚ)) (a := (-77584508849/100000000000 : ℚ))
      (b := (-123353784063/200000000000 : ℚ)) (t := (99400398983949/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_25 :
    Real.log 2 * nodeT 42 * nodeT 25 ≤
      Real.binEntropy (nodeX 42 * nodeX 25 + nodeF 42 * nodeF 25) := by
  have hp : Real.log ((58205119/125000000 : ℚ) : ℝ) ≤ ((-764340431103/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((66794881/125000000 : ℚ) : ℝ) ≤ ((-626687291429/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (58205119/125000000 : ℚ)) (a := (-764340431103/1000000000000 : ℚ))
      (b := (-626687291429/1000000000000 : ℚ)) (t := (49790742071019/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_26 :
    Real.log 2 * nodeT 42 * nodeT 26 ≤
      Real.binEntropy (nodeX 42 * nodeX 26 + nodeF 42 * nodeF 26) := by
  have hp : Real.log ((235483647/500000000 : ℚ) : ℝ) ≤ ((-47060414179/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((264516353/500000000 : ℚ) : ℝ) ≤ ((-127341004589/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (235483647/500000000 : ℚ)) (a := (-47060414179/62500000000 : ℚ))
      (b := (-127341004589/200000000000 : ℚ)) (t := (49862208587569/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_27 :
    Real.log 2 * nodeT 42 * nodeT 27 ≤
      Real.binEntropy (nodeX 42 * nodeX 27 + nodeF 42 * nodeF 27) := by
  have hp : Real.log ((94726093/200000000 : ℚ) : ℝ) ≤ ((-373663935521/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((105273907/200000000 : ℚ) : ℝ) ≤ ((-320875887441/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (94726093/200000000 : ℚ)) (a := (-373663935521/500000000000 : ℚ))
      (b := (-320875887441/500000000000 : ℚ)) (t := (99783249611/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_28 :
    Real.log 2 * nodeT 42 * nodeT 28 ≤
      Real.binEntropy (nodeX 42 * nodeX 28 + nodeF 42 * nodeF 28) := by
  have hp : Real.log ((119073409/250000000 : ℚ) : ℝ) ≤ ((-185430183147/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((130926591/250000000 : ℚ) : ℝ) ≤ ((-161706031443/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (119073409/250000000 : ℚ)) (a := (-185430183147/250000000000 : ℚ))
      (b := (-161706031443/250000000000 : ℚ)) (t := (49915023842597/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_29 :
    Real.log 2 * nodeT 42 * nodeT 29 ≤
      Real.binEntropy (nodeX 42 * nodeX 29 + nodeF 42 * nodeF 29) := by
  have hp : Real.log ((240809989/500000000 : ℚ) : ℝ) ≤ ((-365299951643/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((259190011/500000000 : ℚ) : ℝ) ≤ ((-164261668123/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (240809989/500000000 : ℚ)) (a := (-365299951643/500000000000 : ℚ))
      (b := (-164261668123/250000000000 : ℚ)) (t := (9990249374281/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_30 :
    Real.log 2 * nodeT 42 * nodeT 30 ≤
      Real.binEntropy (nodeX 42 * nodeX 30 + nodeF 42 * nodeF 30) := by
  have hp : Real.log ((24263173680879/50000000000000 : ℚ) : ℝ) ≤ ((-723063290973/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25736826319121/50000000000000 : ℚ) : ℝ) ≤ ((-166025027121/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24263173680879/50000000000000 : ℚ)) (a := (-723063290973/1000000000000 : ℚ))
      (b := (-166025027121/250000000000 : ℚ)) (t := (49966099912467/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_31 :
    Real.log 2 * nodeT 42 * nodeT 31 ≤
      Real.binEntropy (nodeX 42 * nodeX 31 + nodeF 42 * nodeF 31) := by
  have hp : Real.log ((24426912282059/50000000000000 : ℚ) : ℝ) ≤ ((-358168759281/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25573087717941/50000000000000 : ℚ) : ℝ) ≤ ((-670482467919/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24426912282059/50000000000000 : ℚ)) (a := (-358168759281/500000000000 : ℚ))
      (b := (-670482467919/1000000000000 : ℚ)) (t := (780824168723/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_32 :
    Real.log 2 * nodeT 42 * nodeT 32 ≤
      Real.binEntropy (nodeX 42 * nodeX 32 + nodeF 42 * nodeF 32) := by
  have hp : Real.log ((6147662930017/12500000000000 : ℚ) : ℝ) ≤ ((-88707080761/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6352337069983/12500000000000 : ℚ) : ℝ) ≤ ((-338452928297/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6147662930017/12500000000000 : ℚ)) (a := (-88707080761/125000000000 : ℚ))
      (b := (-338452928297/500000000000 : ℚ)) (t := (499755854683/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_33 :
    Real.log 2 * nodeT 42 * nodeT 33 ≤
      Real.binEntropy (nodeX 42 * nodeX 33 + nodeF 42 * nodeF 33) := by
  have hp : Real.log ((24672521857487/50000000000000 : ℚ) : ℝ) ≤ ((-88291607057/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25327478142513/50000000000000 : ℚ) : ℝ) ≤ ((-340066553237/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24672521857487/50000000000000 : ℚ)) (a := (-88291607057/125000000000 : ℚ))
      (b := (-340066553237/500000000000 : ℚ)) (t := (49976175192003/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_34 :
    Real.log 2 * nodeT 42 * nodeT 34 ≤
      Real.binEntropy (nodeX 42 * nodeX 34 + nodeF 42 * nodeF 34) := by
  have hp : Real.log ((24754391158077/50000000000000 : ℚ) : ℝ) ≤ ((-703020111619/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25245608841923/50000000000000 : ℚ) : ℝ) ≤ ((-683370772077/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24754391158077/50000000000000 : ℚ)) (a := (-703020111619/1000000000000 : ℚ))
      (b := (-683370772077/1000000000000 : ℚ)) (t := (49976455060879/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_35 :
    Real.log 2 * nodeT 42 * nodeT 35 ≤
      Real.binEntropy (nodeX 42 * nodeX 35 + nodeF 42 * nodeF 35) := by
  have hp : Real.log ((12459065298043/25000000000000 : ℚ) : ℝ) ≤ ((-21763354079/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12540934701957/25000000000000 : ℚ) : ℝ) ≤ ((-344938877401/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12459065298043/25000000000000 : ℚ)) (a := (-21763354079/31250000000 : ℚ))
      (b := (-344938877401/500000000000 : ℚ)) (t := (99953160004683/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_36 :
    Real.log 2 * nodeT 42 * nodeT 36 ≤
      Real.binEntropy (nodeX 42 * nodeX 36 + nodeF 42 * nodeF 36) := by
  have hp : Real.log ((12540934598633/25000000000000 : ℚ) : ℝ) ≤ ((-689877763041/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12459065401367/25000000000000 : ℚ) : ℝ) ≤ ((-139285464447/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12540934598633/25000000000000 : ℚ)) (a := (-689877763041/1000000000000 : ℚ))
      (b := (-139285464447/200000000000 : ℚ)) (t := (99953160004683/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_37 :
    Real.log 2 * nodeT 42 * nodeT 37 ≤
      Real.binEntropy (nodeX 42 * nodeX 37 + nodeF 42 * nodeF 37) := by
  have hp : Real.log ((1009824345411/2000000000000 : ℚ) : ℝ) ≤ ((-683370780263/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((990175654589/2000000000000 : ℚ) : ℝ) ≤ ((-703020103271/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1009824345411/2000000000000 : ℚ)) (a := (-683370780263/1000000000000 : ℚ))
      (b := (-703020103271/1000000000000 : ℚ)) (t := (49976455060879/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_38 :
    Real.log 2 * nodeT 42 * nodeT 38 ≤
      Real.binEntropy (nodeX 42 * nodeX 38 + nodeF 42 * nodeF 38) := by
  have hp : Real.log ((6352337018321/12500000000000 : ℚ) : ℝ) ≤ ((-676905864727/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6147662981679/12500000000000 : ℚ) : ℝ) ≤ ((-141931327537/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6352337018321/12500000000000 : ℚ)) (a := (-676905864727/1000000000000 : ℚ))
      (b := (-141931327537/200000000000 : ℚ)) (t := (499755854683/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_39 :
    Real.log 2 * nodeT 42 * nodeT 39 ≤
      Real.binEntropy (nodeX 42 * nodeX 39 + nodeF 42 * nodeF 39) := by
  have hp : Real.log ((12745608686937/25000000000000 : ℚ) : ℝ) ≤ ((-42105564331/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12254391313063/25000000000000 : ℚ) : ℝ) ≤ ((-28519659103/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12745608686937/25000000000000 : ℚ)) (a := (-42105564331/62500000000 : ℚ))
      (b := (-28519659103/40000000000 : ℚ)) (t := (19989804388689/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_40 :
    Real.log 2 * nodeT 42 * nodeT 40 ≤
      Real.binEntropy (nodeX 42 * nodeX 40 + nodeF 42 * nodeF 40) := by
  have hp : Real.log ((25573087511293/50000000000000 : ℚ) : ℝ) ≤ ((-167620619/250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24426912488707/50000000000000 : ℚ) : ℝ) ≤ ((-358168755051/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25573087511293/50000000000000 : ℚ)) (a := (-167620619/250000000 : ℚ))
      (b := (-358168755051/500000000000 : ℚ)) (t := (780824168723/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_41 :
    Real.log 2 * nodeT 42 * nodeT 41 ≤
      Real.binEntropy (nodeX 42 * nodeX 41 + nodeF 42 * nodeF 41) := by
  have hp : Real.log ((25736826112473/50000000000000 : ℚ) : ℝ) ≤ ((-664100116513/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((24263173887527/50000000000000 : ℚ) : ℝ) ≤ ((-90382910307/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (25736826112473/50000000000000 : ℚ)) (a := (-664100116513/1000000000000 : ℚ))
      (b := (-90382910307/125000000000 : ℚ)) (t := (49966099912467/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_42_42 :
    Real.log 2 * nodeT 42 * nodeT 42 ≤
      Real.binEntropy (nodeX 42 * nodeX 42 + nodeF 42 * nodeF 42) := by
  have hp : Real.log ((12950282775241/25000000000000 : ℚ) : ℝ) ≤ ((-82219775129/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12049717224759/25000000000000 : ℚ) : ℝ) ≤ ((-182458658007/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12950282775241/25000000000000 : ℚ)) (a := (-82219775129/125000000000 : ℚ))
      (b := (-182458658007/250000000000 : ℚ)) (t := (99906361930489/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_42 (j : ℕ) (hj : j ≤ 42) :
    Real.log 2 * nodeT 42 * nodeT j ≤
      Real.binEntropy (nodeX 42 * nodeX j + nodeF 42 * nodeF j) := by
  interval_cases j
  · exact pair_42_00
  · exact pair_42_01
  · exact pair_42_02
  · exact pair_42_03
  · exact pair_42_04
  · exact pair_42_05
  · exact pair_42_06
  · exact pair_42_07
  · exact pair_42_08
  · exact pair_42_09
  · exact pair_42_10
  · exact pair_42_11
  · exact pair_42_12
  · exact pair_42_13
  · exact pair_42_14
  · exact pair_42_15
  · exact pair_42_16
  · exact pair_42_17
  · exact pair_42_18
  · exact pair_42_19
  · exact pair_42_20
  · exact pair_42_21
  · exact pair_42_22
  · exact pair_42_23
  · exact pair_42_24
  · exact pair_42_25
  · exact pair_42_26
  · exact pair_42_27
  · exact pair_42_28
  · exact pair_42_29
  · exact pair_42_30
  · exact pair_42_31
  · exact pair_42_32
  · exact pair_42_33
  · exact pair_42_34
  · exact pair_42_35
  · exact pair_42_36
  · exact pair_42_37
  · exact pair_42_38
  · exact pair_42_39
  · exact pair_42_40
  · exact pair_42_41
  · exact pair_42_42

end Frankl.Certificate
