import Frankl.CertificateNodes.Row50

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace Frankl.Certificate

theorem pair_52_00 :
    Real.log 2 * nodeT 52 * nodeT 0 ≤
      Real.binEntropy (nodeX 52 * nodeX 0 + nodeF 52 * nodeF 0) := by
  have h : 0 ≤ nodeX 52 * nodeX 0 + nodeF 52 * nodeF 0 := by
    norm_num [nodeX, nodeF, nodeData]
  have h1 : nodeX 52 * nodeX 0 + nodeF 52 * nodeF 0 ≤ 1 := by
    norm_num [nodeX, nodeF, nodeData]
  simpa [nodeT, nodeData] using Real.binEntropy_nonneg h h1

theorem pair_52_01 :
    Real.log 2 * nodeT 52 * nodeT 1 ≤
      Real.binEntropy (nodeX 52 * nodeX 1 + nodeF 52 * nodeF 1) := by
  have hp : Real.log ((17/800 : ℚ) : ℝ) ≤ ((-481424797951/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 6)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((783/800 : ℚ) : ℝ) ≤ ((-10739515837/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/800 : ℚ)) (a := (-481424797951/125000000000 : ℚ))
      (b := (-10739515837/500000000000 : ℚ)) (t := (271644472787/2500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_02 :
    Real.log 2 * nodeT 52 * nodeT 2 ≤
      Real.binEntropy (nodeX 52 * nodeX 2 + nodeF 52 * nodeF 2) := by
  have hp : Real.log ((17/400 : ℚ) : ℝ) ≤ ((-394781400381/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 5)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((383/400 : ℚ) : ℝ) ≤ ((-10857389481/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/400 : ℚ)) (a := (-394781400381/125000000000 : ℚ))
      (b := (-10857389481/250000000000 : ℚ)) (t := (153678644447/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_03 :
    Real.log 2 * nodeT 52 * nodeT 3 ≤
      Real.binEntropy (nodeX 52 * nodeX 3 + nodeF 52 * nodeF 3) := by
  have hp : Real.log ((51/800 : ℚ) : ℝ) ≤ ((-137639304747/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((749/800 : ℚ) : ℝ) ≤ ((-65872744147/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51/800 : ℚ)) (a := (-137639304747/50000000000 : ℚ))
      (b := (-65872744147/1000000000000 : ℚ)) (t := (2753265204337/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_04 :
    Real.log 2 * nodeT 52 * nodeT 4 ≤
      Real.binEntropy (nodeX 52 * nodeX 4 + nodeF 52 * nodeF 4) := by
  have hp : Real.log ((17/200 : ℚ) : ℝ) ≤ ((-308138002811/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((183/200 : ℚ) : ℝ) ≤ ((-88831213703/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/200 : ℚ)) (a := (-308138002811/125000000000 : ℚ))
      (b := (-88831213703/1000000000000 : ℚ)) (t := (17357305525787/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_05 :
    Real.log 2 * nodeT 52 * nodeT 5 ≤
      Real.binEntropy (nodeX 52 * nodeX 5 + nodeF 52 * nodeF 5) := by
  have hp : Real.log ((17/160 : ℚ) : ℝ) ≤ ((-1120980235587/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 4)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((143/160 : ℚ) : ℝ) ≤ ((-11232918497/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/160 : ℚ)) (a := (-1120980235587/500000000000 : ℚ))
      (b := (-11232918497/100000000000 : ℚ)) (t := (2584014701329/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_06 :
    Real.log 2 * nodeT 52 * nodeT 6 ≤
      Real.binEntropy (nodeX 52 * nodeX 6 + nodeF 52 * nodeF 6) := by
  have hp : Real.log ((51/400 : ℚ) : ℝ) ≤ ((-102981945719/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((349/400 : ℚ) : ℝ) ≤ ((-68196312451/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51/400 : ℚ)) (a := (-102981945719/50000000000 : ℚ))
      (b := (-68196312451/500000000000 : ℚ)) (t := (11873962140649/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_07 :
    Real.log 2 * nodeT 52 * nodeT 7 ≤
      Real.binEntropy (nodeX 52 * nodeX 7 + nodeF 52 * nodeF 7) := by
  have hp : Real.log ((119/800 : ℚ) : ℝ) ≤ ((-1905488234553/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((681/800 : ℚ) : ℝ) ≤ ((-32209884303/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (119/800 : ℚ)) (a := (-1905488234553/1000000000000 : ℚ))
      (b := (-32209884303/200000000000 : ℚ)) (t := (26608318703453/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_08 :
    Real.log 2 * nodeT 52 * nodeT 8 ≤
      Real.binEntropy (nodeX 52 * nodeX 8 + nodeF 52 * nodeF 8) := by
  have hp : Real.log ((17/100 : ℚ) : ℝ) ≤ ((-221494605241/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((83/100 : ℚ) : ℝ) ≤ ((-46582394547/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/100 : ℚ)) (a := (-221494605241/125000000000 : ℚ))
      (b := (-46582394547/250000000000 : ℚ)) (t := (29158485150281/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_09 :
    Real.log 2 * nodeT 52 * nodeT 9 ≤
      Real.binEntropy (nodeX 52 * nodeX 9 + nodeF 52 * nodeF 9) := by
  have hp : Real.log ((153/800 : ℚ) : ℝ) ≤ ((-25846465723/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((647/800 : ℚ) : ℝ) ≤ ((-53066358291/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (153/800 : ℚ)) (a := (-25846465723/15625000000 : ℚ))
      (b := (-53066358291/250000000000 : ℚ)) (t := (62571558356843/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_10 :
    Real.log 2 * nodeT 52 * nodeT 10 ≤
      Real.binEntropy (nodeX 52 * nodeX 10 + nodeF 52 * nodeF 10) := by
  have hp : Real.log ((17/80 : ℚ) : ℝ) ≤ ((-774406645307/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((63/80 : ℚ) : ℝ) ≤ ((-238891908279/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/80 : ℚ)) (a := (-774406645307/500000000000 : ℚ))
      (b := (-238891908279/1000000000000 : ℚ)) (t := (33236429070651/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_11 :
    Real.log 2 * nodeT 52 * nodeT 11 ≤
      Real.binEntropy (nodeX 52 * nodeX 11 + nodeF 52 * nodeF 11) := by
  have hp : Real.log ((187/800 : ℚ) : ℝ) ≤ ((-145350311081/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 3)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((613/800 : ℚ) : ℝ) ≤ ((-16640424483/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (187/800 : ℚ)) (a := (-145350311081/100000000000 : ℚ))
      (b := (-16640424483/62500000000 : ℚ)) (t := (70048653467969/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_12 :
    Real.log 2 * nodeT 52 * nodeT 12 ≤
      Real.binEntropy (nodeX 52 * nodeX 12 + nodeF 52 * nodeF 12) := by
  have hp : Real.log ((51/200 : ℚ) : ℝ) ≤ ((-68324586691/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((149/200 : ℚ) : ℝ) ≤ ((-294371060599/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51/200 : ℚ)) (a := (-68324586691/50000000000 : ℚ))
      (b := (-294371060599/1000000000000 : ℚ)) (t := (73321328306619/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_13 :
    Real.log 2 * nodeT 52 * nodeT 13 ≤
      Real.binEntropy (nodeX 52 * nodeX 13 + nodeF 52 * nodeF 13) := by
  have hp : Real.log ((221/800 : ℚ) : ℝ) ≤ ((-1286449026147/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((579/800 : ℚ) : ℝ) ≤ ((-323309250091/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (221/800 : ℚ)) (a := (-1286449026147/1000000000000 : ℚ))
      (b := (-323309250091/1000000000000 : ℚ)) (t := (38154588757099/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_14 :
    Real.log 2 * nodeT 52 * nodeT 14 ≤
      Real.binEntropy (nodeX 52 * nodeX 14 + nodeF 52 * nodeF 14) := by
  have hp : Real.log ((119/400 : ℚ) : ℝ) ≤ ((-1212341053993/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((281/400 : ℚ) : ℝ) ≤ ((-353109877771/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (119/400 : ℚ)) (a := (-1212341053993/1000000000000 : ℚ))
      (b := (-353109877771/1000000000000 : ℚ)) (t := (39513669557813/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_15 :
    Real.log 2 * nodeT 52 * nodeT 15 ≤
      Real.binEntropy (nodeX 52 * nodeX 15 + nodeF 52 * nodeF 15) := by
  have hp : Real.log ((51/160 : ℚ) : ℝ) ≤ ((-571674091253/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((109/160 : ℚ) : ℝ) ≤ ((-383825933001/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51/160 : ℚ)) (a := (-571674091253/500000000000 : ℚ))
      (b := (-383825933001/1000000000000 : ℚ)) (t := (81488440439007/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_16 :
    Real.log 2 * nodeT 52 * nodeT 16 ≤
      Real.binEntropy (nodeX 52 * nodeX 16 + nodeF 52 * nodeF 16) := by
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
      (b := (-207757721979/500000000000 : ℚ)) (t := (16740615620357/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_17 :
    Real.log 2 * nodeT 52 * nodeT 17 ≤
      Real.binEntropy (nodeX 52 * nodeX 17 + nodeF 52 * nodeF 17) := by
  have hp : Real.log ((289/800 : ℚ) : ℝ) ≤ ((-15909141243/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((511/800 : ℚ) : ℝ) ≤ ((-448242137461/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (289/800 : ℚ)) (a := (-15909141243/15625000000 : ℚ))
      (b := (-448242137461/1000000000000 : ℚ)) (t := (85680196461367/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_18 :
    Real.log 2 * nodeT 52 * nodeT 18 ≤
      Real.binEntropy (nodeX 52 * nodeX 18 + nodeF 52 * nodeF 18) := by
  have hp : Real.log ((153/400 : ℚ) : ℝ) ≤ ((-60064164107/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((247/400 : ℚ) : ℝ) ≤ ((-482076210477/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (153/400 : ℚ)) (a := (-60064164107/62500000000 : ℚ))
      (b := (-482076210477/1000000000000 : ℚ)) (t := (21856824979173/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_19 :
    Real.log 2 * nodeT 52 * nodeT 19 ≤
      Real.binEntropy (nodeX 52 * nodeX 19 + nodeF 52 * nodeF 19) := by
  have hp : Real.log ((323/800 : ℚ) : ℝ) ≤ ((-453479702221/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((477/800 : ℚ) : ℝ) ≤ ((-64636904597/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (323/800 : ℚ)) (a := (-453479702221/500000000000 : ℚ))
      (b := (-64636904597/125000000000 : ℚ)) (t := (17790142272463/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_20 :
    Real.log 2 * nodeT 52 * nodeT 20 ≤
      Real.binEntropy (nodeX 52 * nodeX 20 + nodeF 52 * nodeF 20) := by
  have hp : Real.log ((17/40 : ℚ) : ℝ) ≤ ((-427833055027/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((23/40 : ℚ) : ℝ) ≤ ((-553385238181/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/40 : ℚ)) (a := (-427833055027/500000000000 : ℚ))
      (b := (-553385238181/1000000000000 : ℚ)) (t := (18051143975291/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_21 :
    Real.log 2 * nodeT 52 * nodeT 21 ≤
      Real.binEntropy (nodeX 52 * nodeX 21 + nodeF 52 * nodeF 21) := by
  have hp : Real.log ((357/800 : ℚ) : ℝ) ≤ ((-161375189177/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((443/800 : ℚ) : ℝ) ≤ ((-591041957619/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (357/800 : ℚ)) (a := (-161375189177/200000000000 : ℚ))
      (b := (-591041957619/1000000000000 : ℚ)) (t := (45589980455671/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_22 :
    Real.log 2 * nodeT 52 * nodeT 22 ≤
      Real.binEntropy (nodeX 52 * nodeX 22 + nodeF 52 * nodeF 22) := by
  have hp : Real.log ((901/2000 : ℚ) : ℝ) ≤ ((-79739720193/100000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1099/2000 : ℚ) : ℝ) ≤ ((-119749301027/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (901/2000 : ℚ)) (a := (-79739720193/100000000000 : ℚ))
      (b := (-119749301027/200000000000 : ℚ)) (t := (45662993734401/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_23 :
    Real.log 2 * nodeT 52 * nodeT 23 ≤
      Real.binEntropy (nodeX 52 * nodeX 23 + nodeF 52 * nodeF 23) := by
  have hp : Real.log ((459/1000 : ℚ) : ℝ) ≤ ((-389352534459/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((541/1000 : ℚ) : ℝ) ≤ ((-153584000033/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (459/1000 : ℚ)) (a := (-389352534459/500000000000 : ℚ))
      (b := (-153584000033/250000000000 : ℚ)) (t := (11447697512109/12500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_24 :
    Real.log 2 * nodeT 52 * nodeT 24 ≤
      Real.binEntropy (nodeX 52 * nodeX 24 + nodeF 52 * nodeF 24) := by
  have hp : Real.log ((187/400 : ℚ) : ℝ) ≤ ((-3041423721/4000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((213/400 : ℚ) : ℝ) ≤ ((-126034476279/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (187/400 : ℚ)) (a := (-3041423721/4000000000 : ℚ))
      (b := (-126034476279/200000000000 : ℚ)) (t := (91794555492591/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_25 :
    Real.log 2 * nodeT 52 * nodeT 25 ≤
      Real.binEntropy (nodeX 52 * nodeX 25 + nodeF 52 * nodeF 25) := by
  have hp : Real.log ((119/250 : ℚ) : ℝ) ≤ ((-742337424747/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((131/250 : ℚ) : ℝ) ≤ ((-323131797329/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (119/250 : ℚ)) (a := (-742337424747/1000000000000 : ℚ))
      (b := (-323131797329/500000000000 : ℚ)) (t := (45980892257721/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_26 :
    Real.log 2 * nodeT 52 * nodeT 26 ≤
      Real.binEntropy (nodeX 52 * nodeX 26 + nodeF 52 * nodeF 26) := by
  have hp : Real.log ((969/2000 : ℚ) : ℝ) ≤ ((-22644932739/31250000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((1031/2000 : ℚ) : ℝ) ≤ ((-331308987761/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (969/2000 : ℚ)) (a := (-22644932739/31250000000 : ℚ))
      (b := (-331308987761/500000000000 : ℚ)) (t := (46046890354171/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_27 :
    Real.log 2 * nodeT 52 * nodeT 27 ≤
      Real.binEntropy (nodeX 52 * nodeX 27 + nodeF 52 * nodeF 27) := by
  have hp : Real.log ((391/800 : ℚ) : ℝ) ≤ ((-715904167679/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((409/800 : ℚ) : ℝ) ≤ ((-335448285811/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (391/800 : ℚ)) (a := (-715904167679/1000000000000 : ℚ))
      (b := (-335448285811/500000000000 : ℚ)) (t := (92148111449/100000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_28 :
    Real.log 2 * nodeT 52 * nodeT 28 ≤
      Real.binEntropy (nodeX 52 * nodeX 28 + nodeF 52 * nodeF 28) := by
  have hp : Real.log ((493/1000 : ℚ) : ℝ) ≤ ((-88405763117/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((507/1000 : ℚ) : ℝ) ≤ ((-679244275387/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (493/1000 : ℚ)) (a := (-88405763117/125000000000 : ℚ))
      (b := (-679244275387/1000000000000 : ℚ)) (t := (46095664332023/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_29 :
    Real.log 2 * nodeT 52 * nodeT 29 ≤
      Real.binEntropy (nodeX 52 * nodeX 29 + nodeF 52 * nodeF 29) := by
  have hp : Real.log ((1003/2000 : ℚ) : ℝ) ≤ ((-690151671577/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((997/2000 : ℚ) : ℝ) ≤ ((-696151689577/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1003/2000 : ℚ)) (a := (-690151671577/1000000000000 : ℚ))
      (b := (-696151689577/1000000000000 : ℚ)) (t := (9225823134979/10000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_30 :
    Real.log 2 * nodeT 52 * nodeT 30 ≤
      Real.binEntropy (nodeX 52 * nodeX 30 + nodeF 52 * nodeF 30) := by
  have hp : Real.log ((51/100 : ℚ) : ℝ) ≤ ((-33667227663/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((49/100 : ℚ) : ℝ) ≤ ((-356674943937/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51/100 : ℚ)) (a := (-33667227663/50000000000 : ℚ))
      (b := (-356674943937/500000000000 : ℚ)) (t := (46142832202353/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_31 :
    Real.log 2 * nodeT 52 * nodeT 31 ≤
      Real.binEntropy (nodeX 52 * nodeX 31 + nodeF 52 * nodeF 31) := by
  have hp : Real.log ((1037/2000 : ℚ) : ℝ) ≤ ((-656815251309/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((963/2000 : ℚ) : ℝ) ≤ ((-36542452387/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1037/2000 : ℚ)) (a := (-656815251309/1000000000000 : ℚ))
      (b := (-36542452387/50000000000 : ℚ)) (t := (721077663857/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_32 :
    Real.log 2 * nodeT 52 * nodeT 32 ≤
      Real.binEntropy (nodeX 52 * nodeX 32 + nodeF 52 * nodeF 32) := by
  have hp : Real.log ((527/1000 : ℚ) : ℝ) ≤ ((-640554730437/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((473/1000 : ℚ) : ℝ) ≤ ((-748659890487/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (527/1000 : ℚ)) (a := (-640554730437/1000000000000 : ℚ))
      (b := (-748659890487/1000000000000 : ℚ)) (t := (461515919497/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_33 :
    Real.log 2 * nodeT 52 * nodeT 33 ≤
      Real.binEntropy (nodeX 52 * nodeX 33 + nodeF 52 * nodeF 33) := by
  have hp : Real.log ((17/32 : ℚ) : ℝ) ≤ ((-31626127937/50000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((15/32 : ℚ) : ℝ) ≤ ((-378842850847/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/32 : ℚ)) (a := (-31626127937/50000000000 : ℚ))
      (b := (-378842850847/500000000000 : ℚ)) (t := (46152136549377/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_34 :
    Real.log 2 * nodeT 52 * nodeT 34 ≤
      Real.binEntropy (nodeX 52 * nodeX 34 + nodeF 52 * nodeF 34) := by
  have hp : Real.log ((1071/2000 : ℚ) : ℝ) ≤ ((-624554389091/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((929/2000 : ℚ) : ℝ) ≤ ((-30671748829/40000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1071/2000 : ℚ)) (a := (-624554389091/1000000000000 : ℚ))
      (b := (-30671748829/40000000000 : ℚ)) (t := (46152395003461/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_35 :
    Real.log 2 * nodeT 52 * nodeT 35 ≤
      Real.binEntropy (nodeX 52 * nodeX 35 + nodeF 52 * nodeF 35) := by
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
      (b := (-98157808683/125000000000 : ℚ)) (t := (92305020769497/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_36 :
    Real.log 2 * nodeT 52 * nodeT 36 ≤
      Real.binEntropy (nodeX 52 * nodeX 36 + nodeF 52 * nodeF 36) := by
  have hp : Real.log ((221/400 : ℚ) : ℝ) ≤ ((-593301845587/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((179/400 : ℚ) : ℝ) ≤ ((-50254921329/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (221/400 : ℚ)) (a := (-593301845587/1000000000000 : ℚ))
      (b := (-50254921329/62500000000 : ℚ)) (t := (92305020769497/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_37 :
    Real.log 2 * nodeT 52 * nodeT 37 ≤
      Real.binEntropy (nodeX 52 * nodeX 37 + nodeF 52 * nodeF 37) := by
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
      (b := (-823255865903/1000000000000 : ℚ)) (t := (46152395003461/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_38 :
    Real.log 2 * nodeT 52 * nodeT 38 ≤
      Real.binEntropy (nodeX 52 * nodeX 38 + nodeF 52 * nodeF 38) := by
  have hp : Real.log ((1139/2000 : ℚ) : ℝ) ≤ ((-562996496091/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((861/2000 : ℚ) : ℝ) ≤ ((-842807955111/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1139/2000 : ℚ)) (a := (-562996496091/1000000000000 : ℚ))
      (b := (-842807955111/1000000000000 : ℚ)) (t := (461515919497/500000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_39 :
    Real.log 2 * nodeT 52 * nodeT 39 ≤
      Real.binEntropy (nodeX 52 * nodeX 39 + nodeF 52 * nodeF 39) := by
  have hp : Real.log ((459/800 : ℚ) : ℝ) ≤ ((-138890379401/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((341/800 : ℚ) : ℝ) ≤ ((-852729250381/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (459/800 : ℚ)) (a := (-138890379401/250000000000 : ℚ))
      (b := (-852729250381/1000000000000 : ℚ)) (t := (18460239868251/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_40 :
    Real.log 2 * nodeT 52 * nodeT 40 ≤
      Real.binEntropy (nodeX 52 * nodeX 40 + nodeF 52 * nodeF 40) := by
  have hp : Real.log ((289/500 : ℚ) : ℝ) ≤ ((-274090705153/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((211/500 : ℚ) : ℝ) ≤ ((-862749964943/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (289/500 : ℚ)) (a := (-274090705153/500000000000 : ℚ))
      (b := (-862749964943/1000000000000 : ℚ)) (t := (721077663857/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_41 :
    Real.log 2 * nodeT 52 * nodeT 41 ≤
      Real.binEntropy (nodeX 52 * nodeX 41 + nodeF 52 * nodeF 41) := by
  have hp : Real.log ((1173/2000 : ℚ) : ℝ) ≤ ((-106716522177/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((827/2000 : ℚ) : ℝ) ≤ ((-176619552903/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1173/2000 : ℚ)) (a := (-106716522177/200000000000 : ℚ))
      (b := (-176619552903/200000000000 : ℚ)) (t := (46142832202353/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_42 :
    Real.log 2 * nodeT 52 * nodeT 42 ≤
      Real.binEntropy (nodeX 52 * nodeX 42 + nodeF 52 * nodeF 42) := by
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
      (b := (-28245881621/31250000000 : ℚ)) (t := (92261803554451/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_43 :
    Real.log 2 * nodeT 52 * nodeT 43 ≤
      Real.binEntropy (nodeX 52 * nodeX 43 + nodeF 52 * nodeF 43) := by
  have hp : Real.log ((1207/2000 : ℚ) : ℝ) ≤ ((-505009238441/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((793/2000 : ℚ) : ℝ) ≤ ((-57817452369/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1207/2000 : ℚ)) (a := (-505009238441/1000000000000 : ℚ))
      (b := (-57817452369/62500000000 : ℚ)) (t := (46110340831793/50000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_44 :
    Real.log 2 * nodeT 52 * nodeT 44 ≤
      Real.binEntropy (nodeX 52 * nodeX 44 + nodeF 52 * nodeF 44) := by
  have hp : Real.log ((153/250 : ℚ) : ℝ) ≤ ((-245511498233/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((97/250 : ℚ) : ℝ) ≤ ((-189349987871/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (153/250 : ℚ)) (a := (-245511498233/500000000000 : ℚ))
      (b := (-189349987871/200000000000 : ℚ)) (t := (92155412776873/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_45 :
    Real.log 2 * nodeT 52 * nodeT 45 ≤
      Real.binEntropy (nodeX 52 * nodeX 45 + nodeF 52 * nodeF 45) := by
  have hp : Real.log ((493/800 : ℚ) : ℝ) ≤ ((-242051276811/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((307/800 : ℚ) : ℝ) ≤ ((-957763980077/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (493/800 : ℚ)) (a := (-242051276811/500000000000 : ℚ))
      (b := (-957763980077/1000000000000 : ℚ)) (t := (719619244383/781250000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_46 :
    Real.log 2 * nodeT 52 * nodeT 46 ≤
      Real.binEntropy (nodeX 52 * nodeX 46 + nodeF 52 * nodeF 46) := by
  have hp : Real.log ((1241/2000 : ℚ) : ℝ) ≤ ((-238614837167/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((759/2000 : ℚ) : ℝ) ≤ ((-968900682143/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (1241/2000 : ℚ)) (a := (-238614837167/500000000000 : ℚ))
      (b := (-968900682143/1000000000000 : ℚ)) (t := (5753621743481/6250000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_47 :
    Real.log 2 * nodeT 52 * nodeT 47 ≤
      Real.binEntropy (nodeX 52 * nodeX 47 + nodeF 52 * nodeF 47) := by
  have hp : Real.log ((629/1000 : ℚ) : ℝ) ≤ ((-231812011139/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((371/1000 : ℚ) : ℝ) ≤ ((-991553216371/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (629/1000 : ℚ)) (a := (-231812011139/500000000000 : ℚ))
      (b := (-991553216371/1000000000000 : ℚ)) (t := (22979734130129/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_48 :
    Real.log 2 * nodeT 52 * nodeT 48 ≤
      Real.binEntropy (nodeX 52 * nodeX 48 + nodeF 52 * nodeF 48) := by
  have hp : Real.log ((51/80 : ℚ) : ℝ) ≤ ((-225100500973/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((29/80 : ℚ) : ℝ) ≤ ((-253682701171/250000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (51/80 : ℚ)) (a := (-225100500973/500000000000 : ℚ))
      (b := (-253682701171/250000000000 : ℚ)) (t := (18345541637973/20000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_49 :
    Real.log 2 * nodeT 52 * nodeT 49 ≤
      Real.binEntropy (nodeX 52 * nodeX 49 + nodeF 52 * nodeF 49) := by
  have hp : Real.log ((527/800 : ℚ) : ℝ) ≤ ((-417411179123/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((273/800 : ℚ) : ℝ) ≤ ((-1075139932479/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (527/800 : ℚ)) (a := (-417411179123/1000000000000 : ℚ))
      (b := (-1075139932479/1000000000000 : ℚ)) (t := (4546862703273/5000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_50 :
    Real.log 2 * nodeT 52 * nodeT 50 ≤
      Real.binEntropy (nodeX 52 * nodeX 50 + nodeF 52 * nodeF 50) := by
  have hp : Real.log ((17/25 : ℚ) : ℝ) ≤ ((-48207810101/125000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((8/25 : ℚ) : ℝ) ≤ ((-227886856637/200000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (17/25 : ℚ)) (a := (-48207810101/125000000000 : ℚ))
      (b := (-227886856637/200000000000 : ℚ)) (t := (89620679731061/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_51 :
    Real.log 2 * nodeT 52 * nodeT 51 ≤
      Real.binEntropy (nodeX 52 * nodeX 51 + nodeF 52 * nodeF 51) := by
  have hp : Real.log ((561/800 : ℚ) : ℝ) ≤ ((-177445411071/500000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((239/800 : ℚ) : ℝ) ≤ ((-1208148175733/1000000000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (561/800 : ℚ)) (a := (-177445411071/500000000000 : ℚ))
      (b := (-1208148175733/1000000000000 : ℚ)) (t := (21937019589237/25000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem pair_52_52 :
    Real.log 2 * nodeT 52 * nodeT 52 ≤
      Real.binEntropy (nodeX 52 * nodeX 52 + nodeF 52 * nodeF 52) := by
  have hp : Real.log ((289/400 : ℚ) : ℝ) ≤ ((-20314866187/62500000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have hq : Real.log ((111/400 : ℚ) : ℝ) ≤ ((-20030224153/15625000000 : ℚ) : ℝ) := by
    apply log_le_of_approx (e := 2)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  have h := entropy_minorant (p := (289/400 : ℚ)) (a := (-20314866187/62500000000 : ℚ))
      (b := (-20030224153/15625000000 : ℚ)) (t := (85202185633009/100000000000000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) hp (by convert hq using 1 <;> norm_num) (by norm_num)
  convert h using 1 <;> norm_num [nodeT, nodeX, nodeF, nodeData] <;> ring

theorem row_52 (j : ℕ) (hj : j ≤ 52) :
    Real.log 2 * nodeT 52 * nodeT j ≤
      Real.binEntropy (nodeX 52 * nodeX j + nodeF 52 * nodeF j) := by
  interval_cases j
  · exact pair_52_00
  · exact pair_52_01
  · exact pair_52_02
  · exact pair_52_03
  · exact pair_52_04
  · exact pair_52_05
  · exact pair_52_06
  · exact pair_52_07
  · exact pair_52_08
  · exact pair_52_09
  · exact pair_52_10
  · exact pair_52_11
  · exact pair_52_12
  · exact pair_52_13
  · exact pair_52_14
  · exact pair_52_15
  · exact pair_52_16
  · exact pair_52_17
  · exact pair_52_18
  · exact pair_52_19
  · exact pair_52_20
  · exact pair_52_21
  · exact pair_52_22
  · exact pair_52_23
  · exact pair_52_24
  · exact pair_52_25
  · exact pair_52_26
  · exact pair_52_27
  · exact pair_52_28
  · exact pair_52_29
  · exact pair_52_30
  · exact pair_52_31
  · exact pair_52_32
  · exact pair_52_33
  · exact pair_52_34
  · exact pair_52_35
  · exact pair_52_36
  · exact pair_52_37
  · exact pair_52_38
  · exact pair_52_39
  · exact pair_52_40
  · exact pair_52_41
  · exact pair_52_42
  · exact pair_52_43
  · exact pair_52_44
  · exact pair_52_45
  · exact pair_52_46
  · exact pair_52_47
  · exact pair_52_48
  · exact pair_52_49
  · exact pair_52_50
  · exact pair_52_51
  · exact pair_52_52

end Frankl.Certificate
