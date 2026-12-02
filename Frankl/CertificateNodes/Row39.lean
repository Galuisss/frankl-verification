import Frankl.CertificateNodes.Row37

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_39_00 :
    Real.log 2 * nodeT 39 * nodeT 0 ≤
      Real.binEntropy (nodeX 39 * nodeX 0 + nodeF 39 * nodeF 0) := by
  have h : 0 ≤ nodeX 39 * nodeX 0 + nodeF 39 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 39 * nodeX 0 + nodeF 39 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_39_01 :
    Real.log 2 * nodeT 39 * nodeT 1 ≤
      Real.binEntropy (nodeX 39 * nodeX 1 + nodeF 39 * nodeF 1) := by
  have hp : Real.log ((4490053/200000000 : ℚ) : ℝ) ≤ ((-3796452860851/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((195509947/200000000 : ℚ) : ℝ) ≤ ((-11353054309/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4490053/200000000 : ℚ)) (a := (-3796452860851/1000000000000 : ℚ))
      (b := (-11353054309/500000000000 : ℚ)) (t := (58855557393/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_02 :
    Real.log 2 * nodeT 39 * nodeT 2 ≤
      Real.binEntropy (nodeX 39 * nodeX 2 + nodeF 39 * nodeF 2) := by
  have hp : Real.log ((4490053/100000000 : ℚ) : ℝ) ≤ ((-3103305680291/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((95509947/100000000 : ℚ) : ℝ) ≤ ((-22969893427/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4490053/100000000 : ℚ)) (a := (-3103305680291/1000000000000 : ℚ))
      (b := (-22969893427/500000000000 : ℚ)) (t := (33296618133/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_03 :
    Real.log 2 * nodeT 39 * nodeT 3 ≤
      Real.binEntropy (nodeX 39 * nodeX 3 + nodeF 39 * nodeF 3) := by
  have hp : Real.log ((13470159/200000000 : ℚ) : ℝ) ≤ ((-2697840572183/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((186529841/200000000 : ℚ) : ℝ) ≤ ((-34863067449/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13470159/200000000 : ℚ)) (a := (-2697840572183/1000000000000 : ℚ))
      (b := (-34863067449/500000000000 : ℚ)) (t := (596533242843/2000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_04 :
    Real.log 2 * nodeT 39 * nodeT 4 ≤
      Real.binEntropy (nodeX 39 * nodeX 4 + nodeF 39 * nodeF 4) := by
  have hp : Real.log ((4490053/50000000 : ℚ) : ℝ) ≤ ((-2410158499731/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((45509947/50000000 : ℚ) : ℝ) ≤ ((-11761510997/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4490053/50000000 : ℚ)) (a := (-2410158499731/1000000000000 : ℚ))
      (b := (-11761510997/125000000000 : ℚ)) (t := (3760701924393/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_05 :
    Real.log 2 * nodeT 39 * nodeT 5 ≤
      Real.binEntropy (nodeX 39 * nodeX 5 + nodeF 39 * nodeF 5) := by
  have hp : Real.log ((4490053/40000000 : ℚ) : ℝ) ≤ ((-2187014948417/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((35509947/40000000 : ℚ) : ℝ) ≤ ((-59533299847/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4490053/40000000 : ℚ)) (a := (-2187014948417/1000000000000 : ℚ))
      (b := (-59533299847/500000000000 : ℚ)) (t := (559862764731/1250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_06 :
    Real.log 2 * nodeT 39 * nodeT 6 ≤
      Real.binEntropy (nodeX 39 * nodeX 6 + nodeF 39 * nodeF 6) := by
  have hp : Real.log ((13470159/100000000 : ℚ) : ℝ) ≤ ((-2004693391623/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((86529841/100000000 : ℚ) : ℝ) ≤ ((-144680848881/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13470159/100000000 : ℚ)) (a := (-2004693391623/1000000000000 : ℚ))
      (b := (-144680848881/1000000000000 : ℚ)) (t := (2572659230211/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_07 :
    Real.log 2 * nodeT 39 * nodeT 7 ≤
      Real.binEntropy (nodeX 39 * nodeX 7 + nodeF 39 * nodeF 7) := by
  have hp : Real.log ((31430371/200000000 : ℚ) : ℝ) ≤ ((-462635677949/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((168569629/200000000 : ℚ) : ℝ) ≤ ((-170968473621/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (31430371/200000000 : ℚ)) (a := (-462635677949/250000000000 : ℚ))
      (b := (-170968473621/1000000000000 : ℚ)) (t := (5765062739967/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_08 :
    Real.log 2 * nodeT 39 * nodeT 8 ≤
      Real.binEntropy (nodeX 39 * nodeX 8 + nodeF 39 * nodeF 8) := by
  have hp : Real.log ((4490053/25000000 : ℚ) : ℝ) ≤ ((-1717011319171/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((20509947/25000000 : ℚ) : ℝ) ≤ ((-197965836889/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4490053/25000000 : ℚ)) (a := (-1717011319171/1000000000000 : ℚ))
      (b := (-197965836889/1000000000000 : ℚ)) (t := (6317591809059/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_09 :
    Real.log 2 * nodeT 39 * nodeT 9 ≤
      Real.binEntropy (nodeX 39 * nodeX 9 + nodeF 39 * nodeF 9) := by
  have hp : Real.log ((40410477/200000000 : ℚ) : ℝ) ≤ ((-319845656703/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((159589523/200000000 : ℚ) : ℝ) ≤ ((-225712329047/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (40410477/200000000 : ℚ)) (a := (-319845656703/200000000000 : ℚ))
      (b := (-225712329047/1000000000000 : ℚ)) (t := (13556999361177/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_10 :
    Real.log 2 * nodeT 39 * nodeT 10 ≤
      Real.binEntropy (nodeX 39 * nodeX 10 + nodeF 39 * nodeF 10) := by
  have hp : Real.log ((4490053/20000000 : ℚ) : ℝ) ≤ ((-1493867767857/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((15509947/20000000 : ℚ) : ℝ) ≤ ((-127125356759/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4490053/20000000 : ℚ)) (a := (-1493867767857/1000000000000 : ℚ))
      (b := (-127125356759/500000000000 : ℚ)) (t := (7201135140489/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_11 :
    Real.log 2 * nodeT 39 * nodeT 11 ≤
      Real.binEntropy (nodeX 39 * nodeX 11 + nodeF 39 * nodeF 11) := by
  have hp : Real.log ((49390583/200000000 : ℚ) : ℝ) ≤ ((-1398557588053/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((150609417/200000000 : ℚ) : ℝ) ≤ ((-283627523253/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (49390583/200000000 : ℚ)) (a := (-1398557588053/1000000000000 : ℚ))
      (b := (-283627523253/1000000000000 : ℚ)) (t := (15177016127691/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_12 :
    Real.log 2 * nodeT 39 * nodeT 12 ≤
      Real.binEntropy (nodeX 39 * nodeX 12 + nodeF 39 * nodeF 12) := by
  have hp : Real.log ((13470159/50000000 : ℚ) : ℝ) ≤ ((-1311546211063/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((36529841/50000000 : ℚ) : ℝ) ≤ ((-156946758607/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13470159/50000000 : ℚ)) (a := (-1311546211063/1000000000000 : ℚ))
      (b := (-156946758607/500000000000 : ℚ)) (t := (15886086700041/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_13 :
    Real.log 2 * nodeT 39 * nodeT 13 ≤
      Real.binEntropy (nodeX 39 * nodeX 13 + nodeF 39 * nodeF 13) := by
  have hp : Real.log ((58370689/200000000 : ℚ) : ℝ) ≤ ((-123150350339/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((141629311/200000000 : ℚ) : ℝ) ≤ ((-345104208119/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (58370689/200000000 : ℚ)) (a := (-123150350339/100000000000 : ℚ))
      (b := (-345104208119/1000000000000 : ℚ)) (t := (8266722916761/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_14 :
    Real.log 2 * nodeT 39 * nodeT 14 ≤
      Real.binEntropy (nodeX 39 * nodeX 14 + nodeF 39 * nodeF 14) := by
  have hp : Real.log ((31430371/100000000 : ℚ) : ℝ) ≤ ((-289348882809/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((68569629/100000000 : ℚ) : ℝ) ≤ ((-11791264851/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (31430371/100000000 : ℚ)) (a := (-289348882809/250000000000 : ℚ))
      (b := (-11791264851/31250000000 : ℚ)) (t := (8561186696007/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_15 :
    Real.log 2 * nodeT 39 * nodeT 15 ≤
      Real.binEntropy (nodeX 39 * nodeX 15 + nodeF 39 * nodeF 15) := by
  have hp : Real.log ((13470159/40000000 : ℚ) : ℝ) ≤ ((-1088402659749/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((26529841/40000000 : ℚ) : ℝ) ≤ ((-205304639597/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (13470159/40000000 : ℚ)) (a := (-1088402659749/1000000000000 : ℚ))
      (b := (-205304639597/500000000000 : ℚ)) (t := (17655605261973/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_16 :
    Real.log 2 * nodeT 39 * nodeT 16 ≤
      Real.binEntropy (nodeX 39 * nodeX 16 + nodeF 39 * nodeF 16) := by
  have hp : Real.log ((4490053/12500000 : ℚ) : ℝ) ≤ ((-1023864138611/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((8009947/12500000 : ℚ) : ℝ) ≤ ((-17801779999/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4490053/12500000 : ℚ)) (a := (-1023864138611/1000000000000 : ℚ))
      (b := (-17801779999/40000000000 : ℚ)) (t := (3627087469623/4000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_17 :
    Real.log 2 * nodeT 39 * nodeT 17 ≤
      Real.binEntropy (nodeX 39 * nodeX 17 + nodeF 39 * nodeF 17) := by
  have hp : Real.log ((76330901/200000000 : ℚ) : ℝ) ≤ ((-192647903359/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((123669099/200000000 : ℚ) : ℝ) ≤ ((-96141584867/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (76330901/200000000 : ℚ)) (a := (-192647903359/200000000000 : ℚ))
      (b := (-96141584867/200000000000 : ℚ)) (t := (18563807570013/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_18 :
    Real.log 2 * nodeT 39 * nodeT 18 ≤
      Real.binEntropy (nodeX 39 * nodeX 18 + nodeF 39 * nodeF 18) := by
  have hp : Real.log ((40410477/100000000 : ℚ) : ℝ) ≤ ((-181216220591/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((59589523/100000000 : ℚ) : ℝ) ≤ ((-517690415957/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (40410477/100000000 : ℚ)) (a := (-181216220591/200000000000 : ℚ))
      (b := (-517690415957/1000000000000 : ℚ)) (t := (4735585465047/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_19 :
    Real.log 2 * nodeT 39 * nodeT 19 ≤
      Real.binEntropy (nodeX 39 * nodeX 19 + nodeF 39 * nodeF 19) := by
  have hp : Real.log ((85311007/200000000 : ℚ) : ℝ) ≤ ((-170402776337/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((114688993/200000000 : ℚ) : ℝ) ≤ ((-556093310397/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (85311007/200000000 : ℚ)) (a := (-170402776337/200000000000 : ℚ))
      (b := (-556093310397/1000000000000 : ℚ)) (t := (3854482032357/4000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_20 :
    Real.log 2 * nodeT 39 * nodeT 20 ≤
      Real.binEntropy (nodeX 39 * nodeX 20 + nodeF 39 * nodeF 20) := by
  have hp : Real.log ((4490053/10000000 : ℚ) : ℝ) ≤ ((-800720587297/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((5509947/10000000 : ℚ) : ℝ) ≤ ((-596030088747/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (4490053/10000000 : ℚ)) (a := (-800720587297/1000000000000 : ℚ))
      (b := (-596030088747/1000000000000 : ℚ)) (t := (3911031685449/4000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_21 :
    Real.log 2 * nodeT 39 * nodeT 21 ≤
      Real.binEntropy (nodeX 39 * nodeX 21 + nodeF 39 * nodeF 21) := by
  have hp : Real.log ((92061007/200000000 : ℚ) : ℝ) ≤ ((-775865889697/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((107938993/200000000 : ℚ) : ℝ) ≤ ((-123350235731/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (92061007/200000000 : ℚ)) (a := (-775865889697/1000000000000 : ℚ))
      (b := (-123350235731/200000000000 : ℚ)) (t := (9877704058269/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_22 :
    Real.log 2 * nodeT 39 * nodeT 22 ≤
      Real.binEntropy (nodeX 39 * nodeX 22 + nodeF 39 * nodeF 22) := by
  have hp : Real.log ((231282491/500000000 : ℚ) : ℝ) ≤ ((-385484115137/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((268717509/500000000 : ℚ) : ℝ) ≤ ((-62094742303/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (231282491/500000000 : ℚ)) (a := (-385484115137/500000000000 : ℚ))
      (b := (-62094742303/100000000000 : ℚ)) (t := (9893523401739/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_23 :
    Real.log 2 * nodeT 39 * nodeT 23 ≤
      Real.binEntropy (nodeX 39 * nodeX 23 + nodeF 39 * nodeF 23) := by
  have hp : Real.log ((116771219/250000000 : ℚ) : ℝ) ≤ ((-1522488581/2000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((133228781/250000000 : ℚ) : ℝ) ≤ ((-629393109519/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (116771219/250000000 : ℚ)) (a := (-1522488581/2000000000 : ℚ))
      (b := (-629393109519/1000000000000 : ℚ)) (t := (2480303063151/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_24 :
    Real.log 2 * nodeT 39 * nodeT 24 ≤
      Real.binEntropy (nodeX 39 * nodeX 24 + nodeF 39 * nodeF 24) := by
  have hp : Real.log ((47160477/100000000 : ℚ) : ℝ) ≤ ((-751613995863/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((52839523/100000000 : ℚ) : ℝ) ≤ ((-637910733623/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (47160477/100000000 : ℚ)) (a := (-751613995863/1000000000000 : ℚ))
      (b := (-637910733623/1000000000000 : ℚ)) (t := (19888568590149/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_25 :
    Real.log 2 * nodeT 39 * nodeT 25 ≤
      Real.binEntropy (nodeX 39 * nodeX 25 + nodeF 39 * nodeF 25) := by
  have hp : Real.log ((59515583/125000000 : ℚ) : ℝ) ≤ ((-742075559877/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((65484417/125000000 : ℚ) : ℝ) ≤ ((-646501531359/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (59515583/125000000 : ℚ)) (a := (-742075559877/1000000000000 : ℚ))
      (b := (-646501531359/1000000000000 : ℚ)) (t := (9962400543219/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_26 :
    Real.log 2 * nodeT 39 * nodeT 26 ≤
      Real.binEntropy (nodeX 39 * nodeX 26 + nodeF 39 * nodeF 26) := by
  have hp : Real.log ((240322279/500000000 : ℚ) : ℝ) ≤ ((-732627246699/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((259677721/500000000 : ℚ) : ℝ) ≤ ((-655166770877/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (240322279/500000000 : ℚ)) (a := (-732627246699/1000000000000 : ℚ))
      (b := (-655166770877/1000000000000 : ℚ)) (t := (9976699949769/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_27 :
    Real.log 2 * nodeT 39 * nodeT 27 ≤
      Real.binEntropy (nodeX 39 * nodeX 27 + nodeF 39 * nodeF 27) := by
  have hp : Real.log ((96580901/200000000 : ℚ) : ℝ) ≤ ((-727936357089/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((103419099/200000000 : ℚ) : ℝ) ≤ ((-329763855831/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (96580901/200000000 : ℚ)) (a := (-727936357089/1000000000000 : ℚ))
      (b := (-329763855831/500000000000 : ℚ)) (t := (19965171411/20000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_28 :
    Real.log 2 * nodeT 39 * nodeT 28 ≤
      Real.binEntropy (nodeX 39 * nodeX 28 + nodeF 39 * nodeF 28) := by
  have hp : Real.log ((121291113/250000000 : ℚ) : ℝ) ≤ ((-361633684613/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((128708887/250000000 : ℚ) : ℝ) ≤ ((-331953876791/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (121291113/250000000 : ℚ)) (a := (-361633684613/500000000000 : ℚ))
      (b := (-331953876791/500000000000 : ℚ)) (t := (9987267511197/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_29 :
    Real.log 2 * nodeT 39 * nodeT 29 ≤
      Real.binEntropy (nodeX 39 * nodeX 29 + nodeF 39 * nodeF 29) := by
  have hp : Real.log ((244842173/500000000 : ℚ) : ℝ) ≤ ((-713994287291/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((255157827/500000000 : ℚ) : ℝ) ≤ ((-336362907653/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (244842173/500000000 : ℚ)) (a := (-713994287291/1000000000000 : ℚ))
      (b := (-336362907653/500000000000 : ℚ)) (t := (1998903042081/2000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_30 :
    Real.log 2 * nodeT 39 * nodeT 30 ≤
      Real.binEntropy (nodeX 39 * nodeX 30 + nodeF 39 * nodeF 30) := by
  have hp : Real.log ((24598094535903/50000000000000 : ℚ) : ℝ) ≤ ((-44334626461/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25401905464097/50000000000000 : ℚ) : ℝ) ≤ ((-338599407971/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24598094535903/50000000000000 : ℚ)) (a := (-44334626461/62500000000 : ℚ))
      (b := (-338599407971/500000000000 : ℚ)) (t := (9997487087067/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_31 :
    Real.log 2 * nodeT 39 * nodeT 31 ≤
      Real.binEntropy (nodeX 39 * nodeX 31 + nodeF 39 * nodeF 31) := by
  have hp : Real.log ((24687406039163/50000000000000 : ℚ) : ℝ) ≤ ((-705729768779/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25312593960837/50000000000000 : ℚ) : ℝ) ≤ ((-170180237133/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24687406039163/50000000000000 : ℚ)) (a := (-705729768779/1000000000000 : ℚ))
      (b := (-170180237133/250000000000 : ℚ)) (t := (156231516123/156250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_32 :
    Real.log 2 * nodeT 39 * nodeT 32 ≤
      Real.binEntropy (nodeX 39 * nodeX 32 + nodeF 39 * nodeF 32) := by
  have hp : Real.log ((6194179664369/12500000000000 : ℚ) : ℝ) ≤ ((-35105927849/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6305820335631/12500000000000 : ℚ) : ℝ) ≤ ((-684255574607/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6194179664369/12500000000000 : ℚ)) (a := (-35105927849/50000000000 : ℚ))
      (b := (-684255574607/1000000000000 : ℚ)) (t := (99993850083/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_33 :
    Real.log 2 * nodeT 39 * nodeT 33 ≤
      Real.binEntropy (nodeX 39 * nodeX 33 + nodeF 39 * nodeF 33) := by
  have hp : Real.log ((24821375524159/50000000000000 : ℚ) : ℝ) ≤ ((-350158903597/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25178624475841/50000000000000 : ℚ) : ℝ) ≤ ((-171506901487/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24821375524159/50000000000000 : ℚ)) (a := (-350158903597/500000000000 : ℚ))
      (b := (-171506901487/250000000000 : ℚ)) (t := (9999503003403/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_34 :
    Real.log 2 * nodeT 39 * nodeT 34 ≤
      Real.binEntropy (nodeX 39 * nodeX 34 + nodeF 39 * nodeF 34) := by
  have hp : Real.log ((24866031275789/50000000000000 : ℚ) : ℝ) ≤ ((-698520339121/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((25133968724211/50000000000000 : ℚ) : ℝ) ≤ ((-343901369297/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (24866031275789/50000000000000 : ℚ)) (a := (-698520339121/1000000000000 : ℚ))
      (b := (-343901369297/500000000000 : ℚ)) (t := (9999559001079/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_35 :
    Real.log 2 * nodeT 39 * nodeT 35 ≤
      Real.binEntropy (nodeX 39 * nodeX 35 + nodeF 39 * nodeF 35) := by
  have hp : Real.log ((12477671947051/25000000000000 : ℚ) : ℝ) ≤ ((-694935022029/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12522328052949/25000000000000 : ℚ) : ℝ) ≤ ((-345681264879/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12477671947051/25000000000000 : ℚ)) (a := (-694935022029/1000000000000 : ℚ))
      (b := (-345681264879/500000000000 : ℚ)) (t := (19999168000083/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_36 :
    Real.log 2 * nodeT 39 * nodeT 36 ≤
      Real.binEntropy (nodeX 39 * nodeX 36 + nodeF 39 * nodeF 36) := by
  have hp : Real.log ((12522327698681/25000000000000 : ℚ) : ℝ) ≤ ((-21605079939/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12477672301319/25000000000000 : ℚ) : ℝ) ≤ ((-694934993637/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12522327698681/25000000000000 : ℚ)) (a := (-21605079939/31250000000 : ℚ))
      (b := (-694934993637/1000000000000 : ℚ)) (t := (19999168000083/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_37 :
    Real.log 2 * nodeT 39 * nodeT 37 ≤
      Real.binEntropy (nodeX 39 * nodeX 37 + nodeF 39 * nodeF 37) := by
  have hp : Real.log ((1005358720627/2000000000000 : ℚ) : ℝ) ≤ ((-137560553357/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((994641279373/2000000000000 : ℚ) : ℝ) ≤ ((-698520310627/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1005358720627/2000000000000 : ℚ)) (a := (-137560553357/200000000000 : ℚ))
      (b := (-698520310627/1000000000000 : ℚ)) (t := (9999559001079/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_38 :
    Real.log 2 * nodeT 39 * nodeT 38 ≤
      Real.binEntropy (nodeX 39 * nodeX 38 + nodeF 39 * nodeF 38) := by
  have hp : Real.log ((6305820158497/12500000000000 : ℚ) : ℝ) ≤ ((-342127801349/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((6194179841503/12500000000000 : ℚ) : ℝ) ≤ ((-702118528383/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (6305820158497/12500000000000 : ℚ)) (a := (-342127801349/500000000000 : ℚ))
      (b := (-702118528383/1000000000000 : ℚ)) (t := (99993850083/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_39_39 :
    Real.log 2 * nodeT 39 * nodeT 39 ≤
      Real.binEntropy (nodeX 39 * nodeX 39 + nodeF 39 * nodeF 39) := by
  have hp : Real.log ((12633968192809/25000000000000 : ℚ) : ℝ) ≤ ((-341243374989/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((12366031807191/25000000000000 : ℚ) : ℝ) ≤ ((-703922481583/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (12633968192809/25000000000000 : ℚ)) (a := (-341243374989/500000000000 : ℚ))
      (b := (-703922481583/1000000000000 : ℚ)) (t := (3999668006889/4000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_39 (j : ℕ) (hj : j ≤ 39) :
    Real.log 2 * nodeT 39 * nodeT j ≤
      Real.binEntropy (nodeX 39 * nodeX j + nodeF 39 * nodeF j) := by
  interval_cases j
  · exact pair_39_00
  · exact pair_39_01
  · exact pair_39_02
  · exact pair_39_03
  · exact pair_39_04
  · exact pair_39_05
  · exact pair_39_06
  · exact pair_39_07
  · exact pair_39_08
  · exact pair_39_09
  · exact pair_39_10
  · exact pair_39_11
  · exact pair_39_12
  · exact pair_39_13
  · exact pair_39_14
  · exact pair_39_15
  · exact pair_39_16
  · exact pair_39_17
  · exact pair_39_18
  · exact pair_39_19
  · exact pair_39_20
  · exact pair_39_21
  · exact pair_39_22
  · exact pair_39_23
  · exact pair_39_24
  · exact pair_39_25
  · exact pair_39_26
  · exact pair_39_27
  · exact pair_39_28
  · exact pair_39_29
  · exact pair_39_30
  · exact pair_39_31
  · exact pair_39_32
  · exact pair_39_33
  · exact pair_39_34
  · exact pair_39_35
  · exact pair_39_36
  · exact pair_39_37
  · exact pair_39_38
  · exact pair_39_39

end Frankl.Certificate
